"""Independent R-1/R-2 reference, using named binders and lexical environments.

The Scala translator uses typed de Bruijn terms and index substitution. This
reference instead evaluates beta redexes by closures and quotes the resulting
named terms. No production translation code or generated expected outputs are
used here. The input is a test-only dump of Isabelle's native export objects.
"""
import json
from pathlib import Path
import sys


CORE = {
    'Pure.eq': 'eq', 'HOL.eq': 'eq', 'Pure.imp': 'imp', 'HOL.implies': 'imp',
    'Pure.all': 'forall', 'HOL.All': 'forall', 'HOL.True': 'true',
    'HOL.False': 'false', 'HOL.conj': 'and', 'HOL.disj': 'or',
    'HOL.Not': 'not', 'HOL.Ex': 'exists', 'HOL.Ex1': 'unique',
    'HOL.If': 'if', 'Hilbert_Choice.Eps': 'choice', 'Pure.type': 'type',
}


def typ(t):
    tag, *xs = t
    if tag in ('free', 'schematic'):
        name, index, sort = xs
        return ['var', tag, name, index, sorted(set(sort) - {'HOL.type'})]
    name, args = xs
    if name in ('HOL.bool', 'prop'):
        assert not args
        return ['prop']
    if name == 'fun':
        assert len(args) == 2
        return ['arrow', *map(typ, args)]
    if name == 'itself':
        assert len(args) == 1
        return ['itself', typ(args[0])]
    return ['type', name, list(map(typ, args))]


def reference(prop):
    # First collect variables in the *source* traversal order, before beta
    # reduction can erase an occurrence. A key includes its full source type:
    # two variables must not merge merely because bool and prop both map to Prop.
    variables = {}

    def key(t):
        return json.dumps(t, ensure_ascii=False, separators=(',', ':'))

    def collect(t):
        if t[0] in ('free', 'schematic'):
            variables.setdefault(key(t), (object(), typ(t[-1])))
        elif t[0] == 'app':
            collect(t[1])
            collect(t[2])
        elif t[0] == 'abs':
            collect(t[3])
    collect(prop['term'])

    def constant(kind, name, types):
        return ('constant', kind, name, types)

    def apply(f, x):
        return f[2](x) if f[0] == 'closure' else ('apply', f, x)

    def evaluate(t, env):
        tag, *xs = t
        if tag in ('free', 'schematic'):
            return ('variable', variables[key(t)][0])
        if tag == 'bound':
            return env[-xs[0] - 1]
        if tag == 'abs':
            _, ty, body = xs
            return ('closure', typ(ty), lambda x: evaluate(body, env + [x]))
        if tag == 'app':
            return apply(evaluate(xs[0], env), evaluate(xs[1], env))
        if tag == 'ofclass':
            ty, cls = xs
            args = [typ(ty)]
            return apply(constant('class', cls, args), constant('core', 'type', args))
        assert tag == 'const'
        name, tys = xs
        args = list(map(typ, tys))
        if name == 'HOL.Trueprop':
            assert not args
            return ('closure', ['prop'], lambda p: p)
        if name == 'HOL.The':
            return constant('description', name, args)
        if name in CORE:
            return constant('core', CORE[name], args)
        return constant('imported', name, args)

    def quote(t, env):
        if t[0] == 'constant':
            return ['const', *t[1:]]
        if t[0] == 'variable':
            return ['bound', len(env) - 1 - env.index(t[1])]
        if t[0] == 'apply':
            return ['app', quote(t[1], env), quote(t[2], env)]
        assert t[0] == 'closure'
        binder = object()
        return ['abs', t[1], quote(t[2](('variable', binder)), env + [binder])]

    result = evaluate(prop['term'], [])
    # Wrap the lexical value in one closure/forall per generalized variable.
    # Source variable objects already act as fresh bound names when quoted.
    ordered = list(variables.values())
    body = quote(result, [v for v, _ in ordered])
    for _, ty in reversed(ordered):
        body = ['app', ['const', 'core', 'forall', [ty]], ['abs', ty, body]]
    return {'types': [typ(t) for t in prop['types']], 'term': body}


def main():
    path = Path(sys.argv[1] if len(sys.argv) > 1 else 'build/translation-corpus.json')
    corpus = json.loads(path.read_text())
    assert corpus['release'] == 'Isabelle2025-2'
    rows = corpus['cases']
    assert sum(r['group'] == 'generated' for r in rows) == 200
    assert sum(r['group'] == 'selected' for r in rows) == 200
    assert len({r['source']['theorem'] for r in rows}) == 400
    for row in rows:
        expected = reference(row['native'])
        if expected != row['translated']:
            raise AssertionError(f"Reference mismatch: {row['source']['theorem']}\n"
                                 f"expected={expected}\nactual={row['translated']}")
        assert row['source']['prover'] == 'Isabelle'
        assert row['source']['release'] == corpus['release']
        assert row['source']['theory'] and row['source']['session']
    print('Independent reference: 200 generated + 200 selected theorems passed')


if __name__ == '__main__':
    main()
