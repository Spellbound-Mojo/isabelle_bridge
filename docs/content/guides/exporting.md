# Exporting Isabelle/HOL

`isabelle opentheory_export` translates built Isabelle/HOL sessions into self-contained OpenTheory v6 articles (`.art`) paired with machine-readable provenance and exclusion reports (`.json`).

## Two export tiers

The system option `opentheory_export_tier` controls what the exporter writes:

| Tier | Option value | What is exported | Required session build options |
|---|---|---|---|
| **Statements** (default) | `statements` | Declarations, definitions, type definitions, classes, instances, arities, and theorem statements as `source`-annotated `axiom`/`thm` pairs (`opentheory.extended.2`). | `-b -o export_theory=true` |
| **Proofs** | `proofs` | Everything in `statements`, plus step-by-step translated proof derivations for every eligible theorem, compressed with bounded dictionary sharing (`opentheory.extended.3`). | `-b -o export_theory=true -o record_proofs=2 -o export_proofs=true` |

## Exporting statement articles

First build the session with theory exports enabled and retain its heap (`-b`):

```sh
python scripts/isabelle.py run build -b -o threads=2 -o export_theory=true HOL
```

To include a local session directory (such as a project or an AFP entry), pass `-d DIR` to both `build` and `opentheory_export`:

```sh
python scripts/isabelle.py run build -b -o threads=2 -o export_theory=true -d path/to/sessions My_Session
python scripts/isabelle.py run opentheory_export -d path/to/sessions -O build/articles My_Session
```

Use `-t` with a comma-separated list of fully qualified theory names to export a subset of theories:

```sh
python scripts/isabelle.py run opentheory_export \
  -O build/articles \
  -t HOL.Orderings,HOL.Groups \
  HOL
```

Each exported theory is written as a **self-contained** article: `opentheory_export` walks the transitive ancestor dependency graph within the session stack and emits all required declarations, definitions, type definitions, class definitions, class relations, and arities in topological order before emitting the theory's theorems.

## Exporting recorded proofs

Isabelle does not record full proof terms by default. To export proofs without modifying your statement-only `HOL` heap, define a separate session (or pass recording options to a dedicated session) with `export_theory = true`, `record_proofs = 2`, and `export_proofs = true`:

```text
session My_Proofs = Pure +
  options [document = false, threads = 2, parallel_proofs = 1,
    export_theory = true, record_proofs = 2, export_proofs = true]
  sessions HOL
  theories My_Theory
```

Build the session and export with `-o opentheory_export_tier=proofs`:

```sh
python scripts/isabelle.py run build -b -j 1 -o threads=2 -d path/to/sessions My_Proofs
python scripts/isabelle.py run opentheory_export \
  -d path/to/sessions \
  -o opentheory_export_tier=proofs \
  -O build/proof-articles \
  -t My_Proofs.My_Theory \
  My_Proofs
```

### Memory and performance tips

Full proof terms in Isabelle/HOL can be large:

- Limit parallelism during builds (`-j 1 -o threads=2 -o parallel_proofs=1`).
- Export one theory at a time with `-t` rather than an entire session at once.
- Dictionary sharing (`Article_Sharing`) is enabled automatically in `proofs` tier, keeping dictionary peak usage bounded while preserving declaration and effect order.
- On Linux, `scripts/proof_process.py` provides a process-tree RSS and timeout supervisor (`run_bounded`) used by the repository's proof tests.

## Derivation audit and exclusions

Standard Isabelle theory exports omit transitive oracle histories and concrete `typedef` inhabitation witnesses. Before writing articles for a session, `opentheory_export` automatically runs a read-only heap audit (`src/derivation_audit.ML`) and caches the validated result at `build/audit-<SESSION>.yxml`.

Using the audit together with the declaration plan (`src/definition_plan.scala`), the exporter enforces strict fail-closed filtering:

- **Oracle dependencies**: any theorem whose proof body transitively uses an Isabelle oracle (such as `Skip_Proof.cheat_tac` or external solver oracles) is excluded.
- **Unsupported axioms**: only the pinned `Pure`/`HOL` foundation axioms (`src/foundation_axioms.tsv`), conservative constant definitions, `typedef` axioms with aligned inhabitation witnesses, and universal `HOL.type` arities are accepted. Any theorem depending on an unverified raw `axiomatization` is excluded.
- **Unsafe declarations**: declarations whose own witnesses depend on oracles or unsupported axioms taint all dependent theorems.

Every excluded theorem is omitted from the `.art` file and listed explicitly in the `.json` sidecar under `"excluded"` with its source location, oracle names, unsupported axioms, and unsafe declarations.

## Output layout and JSON report

For each exported `<THEORY>` in `<SESSION>`, `opentheory_export` writes:

```text
<OUTPUT>/
  <SESSION>/
    <THEORY>.art     # OpenTheory v6 article (opentheory.extended.2 or .3)
    <THEORY>.json    # Provenance, counts, sharing statistics, and exclusions
```

Key fields in `<THEORY>.json`:

| Field | Description |
|---|---|
| `release` | Pinned Isabelle release (`Isabelle2025-2`). |
| `session`, `theory` | Exported session and fully qualified theory name. |
| `tier` | `"statements"` or `"proofs"`. |
| `self_contained` | `true` — all transitive declarations are included ahead of uses. |
| `theorems_written` | Ordered list of exported theorem names. |
| `theorem_sources` | Full provenance records (`prover`, `release`, `session`, `theory`, `theorem`, `position`). |
| `proof_citations` | External theorems cited as assumptions during proof export (empty in `statements` tier). |
| `definitions`, `foundation_exports`, `class_relations`, `arities`, `checked_native_arities` | Counts of emitted declarations and checked sort rows. |
| `dictionary_sharing` | Sharing statistics (`input_bytes`, `output_bytes`, `operations`, `types_reused`, `terms_reused`, `proofs_reused`, `dictionary_peak`, `dictionary_final`) in `proofs` tier, or `null`. |
| `excluded` | List of excluded theorems with `source`, `oracles`, `unsupported_axioms`, and `unsafe_declarations`. |
| `article_bytes`, `export_seconds` | Serialized UTF-8 byte length and wall-clock export time. |

See [Extended Article Format](../reference/article-format.md) for the exact stack-machine commands emitted in `.art` files.
