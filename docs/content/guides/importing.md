# Importing OpenTheory

`isabelle_bridge` can replay **standard OpenTheory v5 and v6** articles directly inside Isabelle/HOL. Every theorem produced by the importer is constructed exclusively through Isabelle's own inference kernel—no oracles are used and no unproved raw axioms are introduced.

!!! note "Standard vs. extended articles"
    The importer (`opentheory_import` / `opentheory_article`) accepts **standard OpenTheory v5 and v6** articles. Extended articles marked with the `opentheory.extended.*` pragma (emitted by `opentheory_export` for Isabelle's type-class system) are explicitly refused by the standard importer.

## Importing from the command line

Use `isabelle opentheory_import` to check an article and materialize a verified Isabelle theory:

```sh
python scripts/isabelle.py run opentheory_import \
  [-T MAPPING_THEORY] \
  [-L LOCALE] \
  ARTICLE \
  THEORY_NAME
```

- `ARTICLE` — path to a standard OpenTheory `.art` file (up to 16 MiB).
- `THEORY_NAME` — simple Isabelle theory identifier (`[A-Za-z][A-Za-z0-9_]*`).
- `-T MAPPING_THEORY` — existing Isabelle theory (default: `Main`) or local `.thy` path that registers custom type, constant, and fact mappings.
- `-L LOCALE` — optional locale in `MAPPING_THEORY` to enter before replaying the article.

On success, `opentheory_import` atomically writes three files into the current working directory (refusing to overwrite existing files):

- `<THEORY_NAME>.thy` — generated Isabelle theory that imports `OpenTheory_Import.OpenTheory_Import` (and `MAPPING_THEORY`) and runs `opentheory_article "<THEORY_NAME>.art"`.
- `<THEORY_NAME>.art` — verbatim copy of the checked article.
- `<THEORY_NAME>.json` — verification report recording `passed`, `release`, `article`, `article_sha256`, `article_bytes`, `mapping_theory`, `locale`, `theory`, `seconds`, and `interpretation`.

If checking fails at any step, no output files are left behind.

## Importing directly in an Isabelle theory

Instead of the CLI wrapper, you can import `OpenTheory_Import.OpenTheory_Import` inside your own theory and call the `opentheory_article` command directly:

```text
theory My_Imported_Theorems
  imports OpenTheory_Import.OpenTheory_Import
begin

opentheory_article "path/to/article.art"

(* Published theorems are bound as ot_import_1, ot_import_2, ... *)
lemma use_first: True
  by (fact ot_import_1)

end
```

Each published theorem (`thm` command in the article) is registered in the theory (or current locale) as `ot_import_1`, `ot_import_2`, etc. If an exported theorem retains open hypotheses, they are discharged as explicit Isabelle meta-implications (`\<Longrightarrow>`), never dropped.

## Built-in OpenTheory symbols

`OpenTheory_Import` pre-maps the standard OpenTheory boolean and choice vocabulary to Isabelle/HOL using proved HOL lemmas (`ot_true` through `ot_choice` in `thys/OpenTheory_Import.thy`):

| OpenTheory symbol | Isabelle/HOL target |
|---|---|
| `bool`, `->` | `HOL.bool`, `fun` |
| `=`, `select` | `HOL.eq`, `Hilbert_Choice.Eps` |
| `Data.Bool.T`, `Data.Bool.F` | `True`, `False` |
| `Data.Bool./\`, `Data.Bool.\/`, `Data.Bool.==>`, `Data.Bool.~` | `HOL.conj`, `HOL.disj`, `HOL.implies`, `Not` |
| `Data.Bool.!`, `Data.Bool.?`, `Data.Bool.?!`, `Data.Bool.cond` | `All`, `Ex`, `Ex1`, `If` |

Reserved built-in symbols cannot be overwritten by user mappings.

## Custom symbol mappings and evidence

When an article references domain types, constants, or axioms outside the built-in boolean vocabulary, register explicit mappings in a mapping theory before invoking `opentheory_article` (or pass the theory via `-T`):

```text
theory My_Mappings
  imports OpenTheory_Import.OpenTheory_Import
begin

definition my_id :: "'a \<Rightarrow> 'a" where "my_id = (\<lambda>x. x)"

setup \<open>
  OpenTheory_Article.map_const (["Mapped", "identity"], \<^const_name>\<open>my_id\<close>) #>
  OpenTheory_Article.add_fact @{thm my_id_def}
\<close>

end
```

- `OpenTheory_Article.map_type (article_name_parts, native_type_name)` maps an OpenTheory type operator to an existing Isabelle logical type (or type synonym).
- `OpenTheory_Article.map_const (article_name_parts, native_const_name)` maps an OpenTheory constant to an existing Isabelle constant.
- `OpenTheory_Article.add_fact thm` registers a closed, oracle-free Isabelle theorem that the importer may use to discharge matching `axiom`, `defineConst`, or `defineTypeOp` obligations.

Any unmapped symbol or unproved `axiom` is refused immediately. Mapping theories are also checked by `OpenTheory_Article.check_theory` so that a mapping theory containing raw unsupported `axiomatization` declarations is refused.

## Conservative definitions and locales

### New constant definitions

When an article executes `defineConst` or `defineConstList` for a constant not already mapped in the theory, the importer creates a conservative Isabelle definition via `Local_Theory.define` (named `ot_def_<hex>`) and records its defining equation automatically. Existing mapped constants are checked against registered evidence instead of redefining them.

### Locale-scoped parameters and assumptions

Articles parameterized by abstract constants or assumptions can be replayed inside an Isabelle `locale` without introducing global axioms:

```text
locale source_model =
  fixes p :: bool
  assumes source_axiom: p
begin

local_setup \<open>OpenTheory_Article.map_parameter (["Source", "p"], \<^term>\<open>p\<close>)\<close>
local_setup \<open>OpenTheory_Article.add_local_fact @{thm source_axiom}\<close>

opentheory_article "locale_definition.art"

end
```

Or from the CLI:

```sh
python scripts/isabelle.py run opentheory_import \
  -T My_Locale_Mappings \
  -L source_model \
  locale_definition.art \
  Imported_Locale
```

All imported theorems remain scoped to the locale and carry its assumptions explicitly when exported outside the locale; interpreting the locale discharges those assumptions cleanly.

## Safety and resource limits

To guard against malformed or adversarial articles, `thys/opentheory_article.ML` enforces strict bounds before and during replay:

| Limit | Value |
|---|---|
| Maximum article size | 16 MiB (`16 * 1024 * 1024` bytes) |
| Maximum commands | 2,000,000 |
| Maximum dictionary entries | 200,000 |
| Maximum expanded type/term nodes | 100,000 |
| Maximum type/term AST depth | 1,024 |
| UTF-8 & token validation | Strict UTF-8, canonical integers (no `-0` or leading zeros), no control bytes |
| Oracle & axiom checks | Zero oracles (`Thm_Deps.all_oracles`), no extra sort hypotheses, no unresolved flex-flex pairs, no unsupported axioms in mapping theories |
