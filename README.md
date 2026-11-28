# isabelle_bridge

**Export Isabelle/HOL theories and proofs as OpenTheory articles, and replay standard OpenTheory articles in Isabelle/HOL.**

![Isabelle2025-2](https://img.shields.io/badge/Isabelle-2025--2-blue)
![License](https://img.shields.io/badge/license-Apache%202.0%20with%20LLVM%20exceptions-green)

`isabelle_bridge` is an Isabelle/Scala component and Isabelle/ML importer for **Isabelle2025-2**. It provides two command-line tools integrated directly into `isabelle`:

- **`isabelle opentheory_export`** — reads Isabelle's native theory and proof exports (`export_theory`, `export_proofs`), audits every theorem for oracle dependencies and declaration witnesses, and writes self-contained OpenTheory v6 articles (statements or full recorded proofs) alongside JSON provenance and exclusion reports.
- **`isabelle opentheory_import`** (and the `opentheory_article` theory command) — replays standard OpenTheory v5 and v6 articles inside Isabelle/HOL through Isabelle's own kernel, with explicit symbol mappings, conservative constant definitions, locale-scoped parameters and assumptions, and zero oracles.

## Quick start

Requires **Isabelle2025-2** on `PATH` as `isabelle` and Python 3.11+ (or [Pixi](https://pixi.sh/)). All helper commands run inside an isolated Isabelle user home (`.cache/isabelle-home`), leaving `~/.isabelle` untouched.

```sh
# 1. Verify the Isabelle release and build the Scala component
pixi run isabelle-check
pixi run component-build

# 2. Build a session with theory exports enabled
python scripts/isabelle.py run build -b -o threads=2 -o export_theory=true HOL

# 3. Export statement articles for selected theories
python scripts/isabelle.py run opentheory_export -O build/articles -t HOL.Orderings HOL
```

To export full recorded proofs, build a session with `-o record_proofs=2 -o export_proofs=true` and pass `-o opentheory_export_tier=proofs`:

```sh
python scripts/isabelle.py run opentheory_export \
  -o opentheory_export_tier=proofs \
  -O build/proof-articles \
  -t My_Session.My_Theory \
  My_Session
```

To replay a standard OpenTheory `.art` file into a checked Isabelle theory:

```sh
python scripts/isabelle.py run opentheory_import path/to/article.art Imported_Result
```

This checks the article in Isabelle's kernel and writes `Imported_Result.thy`, `Imported_Result.art`, and `Imported_Result.json` into the current directory.

## Documentation

Full end-user guides and format specifications are published at **[spellbound-mojo.github.io/isabelle_bridge](https://spellbound-mojo.github.io/isabelle_bridge/)** and can be built locally with MkDocs:

```sh
pixi run -e docs docs-serve   # live local preview
pixi run -e docs docs-check   # strict build + link/anchor audit
```

| Page | Covers |
|---|---|
| [Getting Started](docs/content/guides/getting-started.md) | Prerequisites, isolated home, building the component, first export and import |
| [Exporting Isabelle/HOL](docs/content/guides/exporting.md) | Statement and proof export workflows, provenance JSON, exclusions, memory tuning |
| [Importing OpenTheory](docs/content/guides/importing.md) | Replaying `.art` files via CLI or `opentheory_article`, custom mappings, locales |
| [CLI & ML API](docs/content/reference/cli-and-api.md) | Tool flags, system options, and the `OpenTheory_Article` ML structure |
| [Extended Article Format](docs/content/reference/article-format.md) | Standard OpenTheory v5/v6 and the `opentheory.extended.*` v6 dialect |
| [Isabelle/HOL Translation](docs/content/reference/translation.md) | Type classes, sorts, overloading, `typedef` witnesses, foundation axioms, and auditing |
| [Testing & Contributing](docs/content/contributing/development.md) | Repository layout and running the test suites |

## Running tests

```sh
pixi run test                  # Python unit tests (no Isabelle invocation required)
pixi run reader-test           # Native export reader integration test
pixi run hol-test              # Full HOL export reader check
pixi run translation-test      # Translation check against independent Python reference
pixi run definition-test       # Definition planning, exclusions, and AFP fixture check
pixi run proof-reader-test     # Native proof recording, reading, and refusal checks
pixi run import-test           # OpenTheory v5/v6 replay, definitions, locales, and negative tests
pixi run -e docs docs-check    # Strict documentation build and link audit
```

## License

Apache License 2.0 with LLVM Exceptions; see [LICENSE](LICENSE).
