"""Small standard articles; expected sequents are stated independently in HOL."""
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'tests/fixtures/import'


class Article:
    def __init__(self, version=6):
        self.lines = [str(version), 'version']
        self.next = 0

    def emit(self, *lines):
        self.lines.extend(map(str, lines))

    def save(self):
        n = self.next
        self.next += 1
        self.emit(n, 'def', 'pop')
        return n

    def ref(self, n):
        self.emit(n, 'ref')

    def name(self, value):
        self.emit('"' + value.replace('\\', '\\\\').replace('"', '\\"') + '"')
        return self.save()

    def call(self, command, *args):
        for arg in args:
            self.ref(arg)
        self.emit(command)
        return self.save()

    def list(self, *args):
        for arg in args:
            self.ref(arg)
        self.emit('nil', *(['cons'] * len(args)))
        return self.save()

    def ty(self, name, *args):
        return self.call('opType', self.call('typeOp', self.name(name)), self.list(*args))

    def var(self, name, ty):
        v = self.call('var', self.name(name), ty)
        return v, self.call('varTerm', v)

    def const(self, name, ty):
        return self.call('constTerm', self.call('const', self.name(name)), ty)

    def eq(self, ty, a, b):
        return self.call('appTerm', self.call('appTerm', self.const('=', self.ty('->', ty, self.ty('->', ty, self.ty('bool')))), a), b)

    def publish(self, proof, conclusion, *hyps):
        self.ref(proof)
        self.ref(self.list(*hyps))
        self.ref(conclusion)
        self.emit('thm')

    def write(self, name):
        (OUT / (name + '.art')).write_text('\n'.join(self.lines) + '\n')


def generate():
    for version in (5, 6):
        a = Article(version)
        b = a.ty('bool')
        x, tx = a.var('x', b)
        y, ty = a.var('y', b)
        identity = a.call('absTerm', x, tx)
        redex = a.call('appTerm', identity, ty)
        refl = a.call('refl', tx)
        a.publish(refl, a.eq(b, tx, tx))
        beta = a.call('betaConv', redex)
        a.publish(beta, a.eq(b, redex, ty))
        abs_thm = a.call('absThm', x, refl)
        a.publish(abs_thm, a.eq(a.ty('->', b, b), identity, identity))
        app_thm = a.call('appThm', a.call('refl', identity), a.call('refl', ty))
        a.publish(app_thm, a.eq(b, redex, redex))
        assume_x = a.call('assume', tx)
        assume_y = a.call('assume', ty)
        a.publish(a.call('eqMp', refl, assume_x), tx, tx)
        a.publish(a.call('deductAntisym', assume_x, assume_y), a.eq(b, tx, ty), tx, ty)
        if version == 6:
            sym = a.call('sym', beta)
            a.publish(sym, a.eq(b, ty, redex))
            a.publish(a.call('trans', beta, sym), a.eq(b, redex, redex))
            eqxx = a.eq(b, tx, tx)
            a.publish(a.call('proveHyp', refl, a.call('assume', eqxx)), eqxx)
            # Dictionary replacement, negative keys, list decomposition and pragmas.
            a.ref(tx)
            a.emit(-1, 'def', 'pop', -1, 'remove', 'pop')
            a.ref(a.list(tx, ty))
            a.emit('hdTl', 'pop', 'pop')
            a.ref(a.name('audit.note'))
            a.emit('pragma')
        a.write(f'rules_v{version}')

    a = Article()
    alpha = a.call('varType', a.name('A'))
    b = a.ty('bool')
    xa, txa = a.var('x', alpha)
    y, ty = a.var('y', b)
    lam = a.call('absTerm', y, txa)
    proof = a.call('refl', lam)
    xb, _ = a.var('x', b)
    types = a.list(a.list(a.name('A'), b))
    terms = a.list(a.list(xb, ty))
    substituted = a.call('subst', a.list(types, terms), proof)
    # A distinct dummy binder prevents capture of the free replacement y.
    z, _ = a.var('z', b)
    expected = a.call('absTerm', z, ty)
    a.publish(substituted, a.eq(a.ty('->', b, b), expected, expected))
    # Simultaneous substitution swaps two variables instead of composing.
    _, tx = a.var('x', b)
    eqxy = a.eq(b, tx, ty)
    assumption = a.call('assume', eqxy)
    swap = a.list(a.list(xb, ty), a.list(y, tx))
    swapped = a.call('subst', a.list(a.list(), swap), assumption)
    eqyx = a.eq(b, ty, tx)
    a.publish(swapped, eqyx, eqyx)
    a.write('substitution')

    a = Article()
    b = a.ty('bool')
    true = a.const('Data.Bool.T', b)
    a.publish(a.call('axiom', a.list(), true), true)
    a.write('evidence')

    a = Article(); b = a.ty('bool'); _, p = a.var('p', b)
    a.publish(a.call('assume', p), p, p)
    a.publish(a.call('axiom', a.list(p), p), p, p)
    a.write('reused_open')

    a = Article(); ty = a.ty('Mapped.existing_type'); _, x = a.var('x', ty)
    a.publish(a.call('refl', x), a.eq(ty, x, x))
    a.write('type_synonym')

    a = Article(); ty = a.ty('bool')
    for _ in range(16):
        ty = a.ty('Mapped.double', ty)
    a.write('type_expansion_limit')

    a = Article()
    alpha = a.call('varType', a.name('A'))
    x, tx = a.var('x', alpha)
    ident = a.call('absTerm', x, tx)
    a.ref(a.name('Mapped.identity'))
    a.ref(ident)
    a.emit('defineConst')
    definition = a.save()
    const = a.save()
    arrow = a.ty('->', alpha, alpha)
    term = a.call('constTerm', const, arrow)
    a.publish(definition, a.eq(arrow, term, ident))
    a.write('definition')

    a = Article()
    b = a.ty('bool')
    x, tx = a.var('x', b)
    ident = a.call('absTerm', x, tx)
    arrow = a.ty('->', b, b)
    f, tf = a.var('f', arrow)
    hypothesis = a.eq(arrow, tf, ident)
    proof = a.call('assume', hypothesis)
    a.ref(a.list(a.list(a.name('Mapped.spec'), f)))
    a.ref(proof)
    a.emit('defineConstList')
    fact = a.save()
    a.emit('hdTl', 'pop')
    const = a.save()
    term = a.call('constTerm', const, arrow)
    a.publish(fact, a.eq(arrow, term, ident))
    a.write('specification')

    for version in (5, 6):
        a = Article(version)
        b = a.ty('bool')
        x, tx = a.var('x', b)
        identity = a.call('absTerm', x, tx)
        true = a.const('Data.Bool.T', b)
        applied = a.call('appTerm', identity, true)
        witness = a.call('axiom', a.list(), applied)
        for name in ('Mapped.unit', 'Mapped.abs', 'Mapped.rep'):
            a.ref(a.name(name))
        a.ref(a.list())
        a.ref(witness)
        a.emit('defineTypeOp')
        rep_abs = a.save()
        abs_rep = a.save()
        rep_c = a.save()
        abs_c = a.save()
        op = a.save()
        unit = a.call('opType', op, a.list())
        abs = a.call('constTerm', abs_c, a.ty('->', b, unit))
        rep = a.call('constTerm', rep_c, a.ty('->', unit, b))
        av, at = a.var('a', unit)
        rv, rt = a.var('r', b)
        ar = a.call('appTerm', abs, a.call('appTerm', rep, at))
        ra = a.eq(b, a.call('appTerm', rep, a.call('appTerm', abs, rt)), rt)
        pr = a.call('appTerm', identity, rt)
        if version == 6:
            eq1 = a.eq(a.ty('->', unit, unit), a.call('absTerm', av, ar), a.call('absTerm', av, at))
            eq2 = a.eq(a.ty('->', b, b), a.call('absTerm', rv, ra), a.call('absTerm', rv, pr))
        else:
            eq1 = a.eq(unit, ar, at)
            eq2 = a.eq(b, pr, ra)
        a.publish(abs_rep, eq1)
        a.publish(rep_abs, eq2)
        a.write(f'typedef_v{version}')


def negatives():
    bad = OUT / 'refuse'
    bad.mkdir(exist_ok=True)
    cases = {
        'underflow': ('refl', 'stack underflow'),
        'kind': ('1\nrefl', 'expected term'),
        'version': ('7\nversion', 'unsupported article version'),
        'misplaced_version': ('nil\npop\n6\nversion', 'misplaced version'),
        'v5_sym': ('5\nversion\nsym', 'requires article version 6'),
        'missing_ref': ('6\nversion\n0\nref', 'undefined dictionary key'),
        'empty_list': ('6\nversion\nnil\nhdTl', 'expected nonempty list'),
        'number': ('01', 'noncanonical number'),
        'negative_zero': ('-0', 'noncanonical number'),
        'escape': ('"bad\\z"', 'invalid name escape'),
        'namespace': ('"a.b"\nvarType', 'variable name must be global'),
        'unmapped': ('"Missing"\ntypeOp', 'unmapped type operator'),
        'escaped_dot': ('"Mapped\\.identity"\nconst', 'unmapped constant'),
        'extension': ('6\nversion\n"opentheory.extended.3"\npragma', 'not standard OpenTheory'),
        'arity': ('"->"\ntypeOp\nnil\nopType', 'Bad number of arguments'),
        'stack': ('nil', 'leaves objects on the stack'),
    }
    for name, (text, error) in cases.items():
        (bad / (name + '.art')).write_text(text + '\n')
        (bad / (name + '.expect')).write_text(error + '\n')

    def reject(name, a, error):
        (bad / (name + '.art')).write_text('\n'.join(a.lines) + '\n')
        (bad / (name + '.expect')).write_text(error + '\n')

    a = Article(); b = a.ty('bool')
    false = a.const('Data.Bool.F', b)
    a.call('axiom', a.list(), false)
    reject('forged_axiom', a, 'missing checked article evidence')

    a = Article(); b = a.ty('bool')
    x, tx = a.var('x', b); y, ty = a.var('y', b)
    a.call('eqMp', a.call('refl', tx), a.call('assume', ty))
    reject('eq_mp', a, 'implies_elim')

    a = Article(); b = a.ty('bool')
    x, tx = a.var('x', b)
    proof = a.call('deductAntisym', a.call('assume', tx), a.call('assume', tx))
    # Both hypotheses were discharged; use a genuine remaining assumption.
    eq = a.eq(b, tx, tx)
    a.call('absThm', x, a.call('assume', eq))
    reject('abstract_hypothesis', a, 'abstract_rule')

    a = Article(); b = a.ty('bool'); x, tx = a.var('x', b)
    a.publish(a.call('refl', tx), a.eq(b, tx, tx), tx)
    reject('published_hypotheses', a, 'published hypotheses mismatch')

    a = Article(); b = a.ty('bool')
    x, tx = a.var('x', b); y, ty = a.var('y', b)
    a.publish(a.call('refl', tx), a.eq(b, ty, ty))
    reject('published_conclusion', a, 'published conclusion mismatch')

    a = Article(); b = a.ty('bool'); x, tx = a.var('x', b)
    pair = a.list(x, tx)
    a.call('subst', a.list(a.list(), a.list(pair, pair)), a.call('refl', tx))
    reject('duplicate_substitution', a, 'duplicate term substitution')

    a = Article(); b = a.ty('bool'); x, tx = a.var('x', b)
    a.ref(a.name('Mapped.identity')); a.ref(tx); a.emit('defineConst')
    reject('open_definition', a, 'free term variables')

    a = Article(); b = a.ty('bool'); x, tx = a.var('x', b)
    false = a.const('Data.Bool.F', b)
    a.ref(a.name('Mapped.identity')); a.ref(a.call('absTerm', x, false)); a.emit('defineConst')
    reject('wrong_definition', a, 'missing checked article evidence')

    a = Article(); b = a.ty('bool'); x, tx = a.var('x', b)
    a.call('const', a.name('Mapped.identity'))
    a.ref(a.name('Mapped.identity')); a.ref(a.call('absTerm', x, tx)); a.emit('defineConst')
    reject('definition_after_use', a, 'definition follows constant use')

    a = Article(); b = a.ty('bool'); _, tx = a.var('x', b)
    _, f = a.var('f', a.ty('->', b, a.ty('->', b, b)))
    t = tx
    for _ in range(18):
        t = a.call('appTerm', a.call('appTerm', f, t), t)
    reject('expanded_term_limit', a, 'term size limit')

    a = Article(); b = a.ty('bool'); x, tx = a.var('x', b)
    a.call('betaConv', tx)
    reject('beta_non_redex', a, 'expects a beta redex')

    # A failed command after a valid export must not publish that prefix.
    a = Article(); b = a.ty('bool'); x, tx = a.var('x', b)
    a.publish(a.call('refl', tx), a.eq(b, tx, tx))
    a.emit('unknown_command')
    reject('late_failure', a, 'unknown article command')


def declarations():
    # Independent input programs for I4.2. HOL expectations live in the theories.
    a = Article()
    alpha = a.call('varType', a.name('A'))
    x, tx = a.var('x', alpha)
    body = a.call('absTerm', x, tx)
    a.ref(a.name('Fresh.identity')); a.ref(body); a.emit('defineConst')
    proof = a.save(); c = a.save()
    arrow = a.ty('->', alpha, alpha)
    value = a.call('constTerm', c, arrow)
    a.publish(proof, a.eq(arrow, value, body))
    b = a.ty('bool')
    value_b = a.call('constTerm', c, a.ty('->', b, b))
    a.publish(a.call('refl', value_b), a.eq(a.ty('->', b, b), value_b, value_b))
    a.write('new_definition')
    late = Article(); late.lines = a.lines + ['unknown_command']; late.write('new_definition_late')

    a = Article(); b = a.ty('bool')
    f, tf = a.var('f', b); g, tg = a.var('g', b)
    true = a.const('Data.Bool.T', b); false = a.const('Data.Bool.F', b)
    hf = a.eq(b, tf, true); hg = a.eq(b, tg, false)
    proof = a.call('deductAntisym', a.call('assume', hf), a.call('assume', hg))
    a.ref(a.list(a.list(a.name('Fresh.true'), f), a.list(a.name('Fresh.false'), g)))
    a.ref(proof); a.emit('defineConstList')
    fact = a.save()
    a.emit('hdTl'); tail = a.save(); fc = a.save()
    a.ref(tail); a.emit('hdTl', 'pop'); gc = a.save()
    fc = a.call('constTerm', fc, b); gc = a.call('constTerm', gc, b)
    a.publish(fact, a.eq(b, a.eq(b, fc, true), a.eq(b, gc, false)))
    a.write('new_specification')

    a = Article(); b = a.ty('bool'); p = a.const('Source.p', b)
    proof = a.call('axiom', a.list(), p)
    a.publish(proof, p)
    a.ref(a.name('Fresh.copy')); a.ref(p); a.emit('defineConst')
    definition = a.save(); c = a.save(); q = a.call('constTerm', c, b)
    a.publish(definition, a.eq(b, q, p))
    a.publish(a.call('eqMp', a.call('sym', definition), proof), q)
    a.write('locale_definition')

    # Ambient locale assumptions must not erase explicit article hypotheses.
    a = Article(); b = a.ty('bool'); p = a.const('Source.p', b)
    a.publish(a.call('assume', p), p)
    a.write('locale_erased_hypothesis')

    a = Article(); b = a.ty('bool'); p = a.const('Source.p', b)
    a.publish(a.call('assume', p), p, p)
    a.write('locale_open')

    a = Article(); alpha = a.call('varType', a.name('A'))
    a.const('Source.p', alpha)
    a.write('locale_wrong_instance')

    a = Article(); alpha = a.call('varType', a.name('A')); b = a.ty('bool')
    x = a.const('Source.x', alpha)
    proof = a.call('refl', x)
    a.call('subst', a.list(a.list(a.list(a.name('A'), b)), a.list()), proof)
    a.write('locale_changed_parameter')


if __name__ == '__main__':
    generate()
    negatives()
    declarations()
