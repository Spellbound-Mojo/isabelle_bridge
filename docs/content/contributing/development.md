# Testing & Contributing

## Repository layout

```text
etc/
  build.props          Isabelle/Scala component definition (lib/isabelle_bridge.jar)
  options              Component options (opentheory_export_tier)
  settings             Component environment (ISABELLE_BRIDGE_HOME)
src/
  bridge_tool.scala        `isabelle opentheory_export` CLI entry point
  import_tool.scala        `isabelle opentheory_import` CLI entry point
  export_reader.scala      Native Isabelle Export_Theory reader
  proof_reader.scala       Native Isabelle proof-term export reader
  derivation_audit.ML      Read-only heap audit for oracles, typedefs, and sorts
  derivation_audit.scala   Audit YXML reader and validator
  definition_plan.scala    Dependency graph, foundation matching, and exclusions
  statement_syntax.scala   Internal typed syntax and core symbol names
  translate.scala          Pure/HOL -> OpenTheory syntax translator
  article_writer.scala     Extended OpenTheory v6 stack writer and Native_Names
  article_sharing.scala    Bounded DAG dictionary sharing pass
  statement_articles.scala Self-contained statement article emitter
  proof_commands.scala     Pure rule derivations in OpenTheory commands
  proof_translate.scala    Native proof-term -> OpenTheory proof translator
  proof_articles.scala     Two-pass proof article emitter
  foundation_axioms.tsv    Pinned Isabelle2025-2 Pure/HOL foundation digests
thys/
  ROOT                     Session definition for OpenTheory_Import
  OpenTheory_Import.thy    Built-in OpenTheory bool lemmas and command registration
  opentheory_article.ML    Kernel-checked standard OpenTheory v5/v6 importer
scripts/
  isabelle.py              Pinned release check, component build, isolated home runner
  afp.py                   Pinned AFP-2025-2 AnselmGod fixture fetcher
  proof_process.py         Memory- and timeout-bounded process-tree runner
  test_*.py                Integration test drivers
  check_docs.py            Strict MkDocs build + HTML link/anchor/search audit
tests/
  *.scala                  Scala unit and corpus tests (compiled into the component)
  test_*.py                Python unit tests (run without Isabelle)
  reference_translation.py Independent Python translation reference
  typedef_alignment.ML     Typedef witness alignment and refusal checks
  fixtures/                Isabelle fixture sessions and OpenTheory test articles
docs/
  content/                 MkDocs documentation pages
  theme/                   Custom MkDocs theme
```

## Running the test suites

### Fast offline tests (no Isabelle required)

```sh
pixi run test                # Python unit tests: runner isolation and resource supervisor
pixi run -e docs docs-check  # Strict MkDocs build and HTML link/anchor/search audit
```

### Isabelle integration tests (requires Isabelle2025-2)

Every test script runs inside `.cache/isabelle-home` and asserts before and after execution that the developer's `~/.isabelle` directory is untouched.

```sh
pixi run isabelle-check            # Verify Isabelle2025-2 on PATH
pixi run component-build           # Build lib/isabelle_bridge.jar
pixi run reader-test               # Native export reader and fixture build checks
pixi run hol-test                  # Full HOL native export reader gate
pixi run translation-test          # Compare Scala translation against tests/reference_translation.py
pixi run definition-test           # Audits, declaration plans, HOL and pinned AFP exclusions
pixi run proof-reader-test         # Proof recording, reading, and refusal checks
pixi run fields-proof-reader-test  # Proof reading check on HOL.Fields
pixi run import-test               # Standard OpenTheory v5/v6 replay, definitions, locales, mutations
```

## Building the documentation locally

```sh
pixi run -e docs docs-serve   # Local dev server with live reload
pixi run -e docs docs-check   # Strict build + full link, anchor, and search-index verification
```

## Coding conventions

- **Never touch `~/.isabelle`**: always invoke Isabelle through `scripts/isabelle.py`.
- **Fail closed**: translate every Isabelle construct according to its exact semantics or raise an explicit refusal—never fall back to oracles or silent approximations.
- **Zero-oracle guarantee**: exported articles exclude oracle-tainted theorems; imported articles verify every theorem through Isabelle's kernel with `Thm_Deps.all_oracles` checked empty.
- **Keep documentation in sync**: run `pixi run -e docs docs-check` after editing any page under `docs/content/` or `mkdocs.yml`.
