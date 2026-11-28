# Isabelle/HOL Translation

This page summarizes how `isabelle_bridge` translates Isabelle's `Pure`/`HOL` logic into OpenTheory articles (`src/translate.scala`, `src/definition_plan.scala`, `src/statement_articles.scala`, `src/proof_translate.scala`, and `src/proof_commands.scala`).

## Logic embedding (`Pure` + `HOL` $\to$ HOL)

Isabelle/HOL is formulated inside the meta-logic `Pure` (`prop`, `Pure.all`, `Pure.imp`, `Pure.eq`, `HOL.Trueprop`). The translator maps both `Pure.prop` and `HOL.bool` to OpenTheory's `bool` type and translates meta-level connectives to their HOL object-level counterparts:

| Isabelle construct | Translated target |
|---|---|
| `prop`, `HOL.bool` | `bool` |
| `fun` | `->` |
| `itself` / `Pure.type` | `core.itself` / `core.TYPE` |
| `HOL.Trueprop P` | `P` |
| `Pure.all (\<lambda>x. P x)` | `Data.Bool.! (\<lambda>x. P x)` |
| `Pure.imp P Q` | `Data.Bool.==> P Q` |
| `Pure.eq t u` | `= t u` |
| `Pure.conjunction P Q` | `Data.Bool./\ P Q` |
| `OFCLASS(T, c)` | `class.<c> (core.TYPE :: T core.itself)` |

In `proofs` tier, `src/proof_commands.scala` derives the `Pure` inference rules (`Pure.reflexive`, `Pure.symmetric`, `Pure.transitive`, `Pure.equal_intr`, `Pure.equal_elim`, `Pure.combination`, `Pure.abstract_rule`, `Pure.beta`, etc.) directly using equality-based OpenTheory stack commands.

## Foundation axioms

The pinned `Pure` and `HOL` foundation axioms are listed with their normalized SHA-1 proposition digests in `src/foundation_axioms.tsv`. `Definition_Plan` matches exported axioms against this table so that only the exact pinned foundation schemes are accepted as foundational exports; any unexpected raw axiom in a user theory is flagged and excluded.

## Definitions, overloading, and type classes

`src/definition_plan.scala` classifies every declaration in the transitive session graph into an acyclic dependency plan:

- **Constant definitions & abbreviations**: emitted with `defineConst`.
- **Overloaded constants & instances**: declared once via `overloadedConst` and populated with individual `defineInstance` equations.
- **Type classes**: Isabelle class predicate definitions (`Pure.eq (OFCLASS('a, c)) (...)`) are split into explicit superclass prefixes and the remaining class axiom, then emitted with `defineClass`.
- **Class relations & type-constructor arities**:
  - Universal `HOL.type` arities are emitted first so they supply the weakest domain shared by unrelated classes.
  - Non-trivial subclass edges (`classrel`) are emitted via `classRelation` with their audited witnesses.
  - Type-constructor arities are topologically sorted by class rank; redundant instances already implied by a stronger instance or weaker argument sorts are skipped as declarations, while every native arity row is still independently checked via `ofClass`.

## Type definitions (`typedef`)

Isabelle's `typedef` mechanism stores an existential inhabitation theorem (`\<exists>x. x \<in> A`), whereas OpenTheory's `defineTypeOp` expects a concrete predicate application `P t`:

1. `src/derivation_audit.ML` aligns each `typedef`'s inhabitation theorem against the exact native parameter identities and sorts of the `typedef` axiom (rejecting non-injective renaming or sort mismatches).
2. Using `HOL.Hilbert_Choice.someI_ex`, the audit derives a concrete `SOME` witness in a private read-only context without altering the native theorem or introducing oracles.
3. If a `typedef` declares phantom type parameters that do not appear in its representation type or predicate, `Statement_Articles.typedef_witness` retains them via a beta-equivalent identity guard `((\<lambda>f::'a\<Rightarrow>'a. body) (\<lambda>y::'a. y))` so `defineTypeOp` sees the exact native type-parameter list.

## Oracle and witness auditing

Because Isabelle's standard `export_theory` output does not record transitive oracle usage for theorems or `typedef`/sort witnesses, `src/derivation_audit.ML` inspects the built session heap directly:

- Traverses theorem proof bodies with node-ID memoization to collect transitive oracle names (`PBody`).
- Cross-checks oracle results against `Thm_Deps.all_oracles` on selected theorems when `BRIDGE_AUDIT_VERIFY=1`.
- Validates that every class relation and arity witness matches its native exported proposition digest.
- Any theorem, `typedef` witness, class relation, or arity with a non-empty oracle set is rejected or excluded and reported in the theory's `.json` sidecar.
