"""Measure dictionary-free pure computations without materializing huge proof trees.

Effectful results remain distinct dictionary leaves, so declaration/provenance
commands are never duplicated. All first computations stay in order. Repeated
pure type, term and proof computations expand at their uses. The byte count is
exact for this expansion; optional emission is permitted only below a bound.
"""
from dataclasses import dataclass
from pathlib import Path

HEADER = '6\nversion\n"opentheory.extended.3"\npragma\n'
SIGNATURES = dict(nil=('', 'L'), cons=('*L', 'L'), typeOp=('Q', 'O'), opType=('OL', 'Y'),
    varType=('Q', 'Y'), const=('Q', 'C'), constTerm=('CY', 'T'), var=('QY', 'V'),
    varTerm=('V', 'T'), appTerm=('TT', 'T'), absTerm=('VT', 'T'), refl=('T', 'H'),
    assume=('T', 'H'), betaConv=('T', 'H'), absThm=('VH', 'H'), appThm=('HH', 'H'),
    eqMp=('HH', 'H'), deductAntisym=('HH', 'H'), trans=('HH', 'H'), proveHyp=('HH', 'H'),
    subst=('LH', 'H'), sym=('H', 'H'), axiom=('LT', 'H'), thm=('HLT', ''),
    defineConst=('QT', 'CH'), defineTypeOp=('QQQLH', 'OCCHH'), pragma=('*', ''),
    sortedVarType=('QL', 'Y'), overloadedConst=('QY', 'C'), defineInstance=('CLT', 'H'),
    defineClass=('QLLT', 'C'), instance=('OLQH', ''), classRelation=('QQH', ''),
    ofClass=('YQ', 'H'), definitionThm=('C', 'H'), source=('L', ''))
# Include state-sensitive lookups: repeating those after a theory change could
# select different evidence. Their checked results are leaves of the expansion.
RETAIN = {'axiom', 'thm', 'defineConst', 'defineTypeOp', 'pragma', 'overloadedConst',
          'defineInstance', 'defineClass', 'instance', 'classRelation', 'source',
          'ofClass', 'definitionThm', 'sortedVarType'}


@dataclass(frozen=True, slots=True)
class Value:
    kind: str
    tail: str
    arguments: tuple
    size: int


def decimal(value):
    # The expansion can have thousands of digits. Keep Python's global string
    # conversion guard intact and convert only bounded nine-digit chunks.
    parts = []
    while value:
        value, rest = divmod(value, 1000000000)
        parts.append(rest)
    return str(parts[-1]) + ''.join(f'{p:09d}' for p in reversed(parts[:-1])) if parts else '0'


def measure(path, output=None, max_bytes=16777216):
    stack, dictionary, operations = [], {}, []
    operation_count = 0
    slots = 0
    size = len(HEADER)
    with Path(path).open() as stream:
        assert ''.join(next(stream) for _ in range(4)) == HEADER
        for position, line in enumerate(stream):
            if position >= 100000000:
                raise ValueError('Unshared measurement token limit')
            token = line.rstrip('\n')
            if token[:1] == '"' or token.isdecimal():
                stack.append(Value('Q' if token.startswith('"') else 'N', line, (), len(line.encode())))
                continue
            if token in {'def', 'ref', 'remove'}:
                key = stack.pop()
                assert key.kind == 'N'
                key = int(key.tail)
                if token == 'def':
                    dictionary[key] = stack[-1]
                else:
                    stack.append(dictionary[key])
                    if token == 'remove':
                        del dictionary[key]
                continue
            if token == 'pop':
                stack.pop()
                continue
            inputs, outputs = SIGNATURES[token]
            assert len(stack) >= len(inputs)
            args = tuple(stack[-len(inputs):]) if inputs else ()
            if inputs:
                del stack[-len(inputs):]
            assert all(t == '*' or v.kind == t for t, v in zip(inputs, args))
            cost = sum(v.size for v in args) + len(line.encode())
            if cost.bit_length() > 65536:
                raise ValueError('Expanded byte count exceeds 65536-bit arithmetic bound')
            suffix = ''
            if token in RETAIN:
                keys = list(range(slots, slots + len(outputs)))
                slots += len(outputs)
                for kind, key in zip(outputs, keys):
                    text = f'{key}\nref\n'
                    stack.append(Value(kind, text, (), len(text)))
                suffix = ''.join(f'{key}\ndef\npop\n' for key in reversed(keys))
            else:
                assert len(outputs) == 1
                stack.append(Value(outputs, line, args if output is not None else (), cost))
                suffix = 'pop\n'
            if output is not None:
                operations.append((args, line + suffix))
            operation_count += 1
            size += cost + len(suffix)
            if operation_count > 8000000 or len(stack) > 65536:
                raise ValueError('Unshared measurement graph/stack limit')
    assert not stack
    cleanup = ''.join(f'{key}\nremove\npop\n' for key in range(slots))
    size += len(cleanup)
    if output is not None:
        if size > max_bytes or slots > 65536:
            raise ValueError('Expanded article exceeds the emission byte/dictionary bound')
        with Path(output).open('w') as stream:
            stream.write(HEADER)
            for args, suffix in operations:
                pending = [suffix, *reversed(args)]
                while pending:
                    value = pending.pop()
                    if isinstance(value, str):
                        stream.write(value)
                    else:
                        pending.append(value.tail)
                        pending.extend(reversed(value.arguments))
            stream.write(cleanup)
        assert Path(output).stat().st_size == size
    return dict(expanded_bytes=decimal(size), retained_effect_results=slots,
                operations=operation_count, emitted=output is not None,
                method='Expand pure computations; preserve ordered effects and their result identities')


if __name__ == '__main__':
    import argparse
    import json
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('article', type=Path)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--report', required=True, type=Path)
    args = parser.parse_args()
    args.report.write_text(json.dumps(measure(args.article, args.output), indent=2) + '\n')
