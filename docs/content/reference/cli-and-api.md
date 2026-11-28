# CLI & ML API Reference

## `scripts/isabelle.py`

All Isabelle invocations should go through `scripts/isabelle.py`, which verifies the pinned release (`Isabelle2025-2`) and isolates `HOME` and `USER_HOME` to `.cache/isabelle-home`.

```text
python scripts/isabelle.py check        # Verify `isabelle version` is Isabelle2025-2
python scripts/isabelle.py build        # Register component and run `isabelle scala_build`
python scripts/isabelle.py run ARGS...  # Execute `isabelle ARGS...` in the isolated home
```

## `isabelle opentheory_export`

Export theories or recorded proofs from built Isabelle sessions as extended OpenTheory v6 articles.

```text
Usage: isabelle opentheory_export [OPTIONS] SESSIONS ...

Options:
  -o OPTION    Override Isabelle system OPTION (via NAME=VAL or NAME)
  -d DIR       Include a session directory (repeatable)
  -O DIR       Output directory (default: build/articles)
  -t THEORIES  Comma-separated theory names (default: all session theories)
```

### Component options and settings

Defined in `etc/options` and `etc/settings`:

| Name | Default | Description |
|---|---|---|
| `opentheory_export_tier` | `"statements"` | Export tier: `"statements"` (statement articles with provenance) or `"proofs"` (recorded proof articles with dictionary sharing). |
| `ISABELLE_BRIDGE_HOME` | `$COMPONENT` | Root directory of the registered `isabelle_bridge` component. |

### Audit environment variables

Used internally when invoking `src/derivation_audit.ML`:

| Variable | Description |
|---|---|
| `BRIDGE_AUDIT_OUTPUT` | Output path for the YXML derivation audit file (`build/audit-<SESSION>.yxml`). |
| `BRIDGE_AUDIT_VERIFY` | Set to `"1"` to cross-check cached oracle traversal against `Thm_Deps.all_oracles` on selected theorems. |

## `isabelle opentheory_import`

Replay a standard OpenTheory v5/v6 article through Isabelle's kernel and emit checked theory artifacts.

```text
Usage: isabelle opentheory_import [-T MAPPING_THEORY] [-L LOCALE] ARTICLE THEORY_NAME

Options:
  -T THEORY    Existing mapping theory (default: Main); may be a local .thy path
               registering OpenTheory_Article.map_type, map_const, and add_fact
  -L LOCALE    Enter this locale from the mapping theory, with its registered
               fixed parameters and checked local evidence
```

Outputs created in the current working directory (existing files are refused):

- `THEORY_NAME.thy`
- `THEORY_NAME.art`
- `THEORY_NAME.json`

## Isabelle theory command: `opentheory_article`

Provided by `thys/OpenTheory_Import.thy` (session `OpenTheory_Import` in `thys/ROOT`):

```text
opentheory_article "<path-to-article.art>"
```

Parses and replays the named standard OpenTheory v5/v6 file in the current theory or locale context, creates conservative definitions (`ot_def_<hex>`) for unmapped `defineConst` / `defineConstList` commands, and binds each exported `thm` sequentially as `ot_import_1`, `ot_import_2`, …

## Isabelle/ML structure: `OpenTheory_Article`

Defined in `thys/opentheory_article.ML`.

### Registration functions

| Function | Signature | Purpose |
|---|---|---|
| `map_type` | `string list * string -> theory -> theory` | Maps an OpenTheory namespace-qualified type name (split into components) to a logical Isabelle type or type synonym. Refuses reserved `bool` / `->` names and nonterminal types. |
| `map_const` | `string list * string -> theory -> theory` | Maps an OpenTheory constant name to an existing Isabelle constant. Refuses reserved built-in `bool` / equality / choice names. |
| `add_fact` | `thm -> theory -> theory` | Registers a closed, oracle-free Isabelle theorem as checked evidence for article `axiom`, `defineConst`, or `defineTypeOp` obligations. |
| `map_parameter` | `string list * term -> local_theory -> local_theory` | Maps an OpenTheory constant name to a fixed free variable in the current locale/context. |
| `add_local_fact` | `thm -> local_theory -> local_theory` | Registers a theorem whose hypotheses are contained in the current locale's ambient assumptions. |

### Replay and validation functions

| Function | Signature | Purpose |
|---|---|---|
| `check_theory` | `theory -> unit` | Verifies that a theory adds only conservative definitions, `typedef` axioms, and universal `HOL.type` arities beyond `Main`. Raises `ERROR` on unsupported axioms. |
| `replay` | `bool -> Proof.context -> string -> ({proof: thm, hypotheses: cterm list} list * Proof.context)` | Replays a standard OpenTheory article text. When the first boolean argument (`declarations`) is `true`, unmapped `defineConst` / `defineConstList` commands create conservative local definitions. |
| `read` | `Proof.context -> string -> thm list` | Read-only convenience wrapper around `replay false`, returning the checked exported theorems without modifying the context. |

### Built-in HOL lemmas (`OpenTheory_Import`)

`thys/OpenTheory_Import.thy` proves the eleven standard OpenTheory boolean and choice definitions inside `Main` and registers them automatically:

`ot_true`, `ot_and`, `ot_imp`, `ot_all`, `ot_false`, `ot_or`, `ot_exists`, `ot_not`, `ot_unique`, `ot_cond`, `ot_choice` (plus `TrueI`).
