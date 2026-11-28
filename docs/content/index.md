# isabelle_bridge

<div class="hero" markdown="1">

Export **Isabelle/HOL** theories, definitions, type classes, and recorded proofs as **OpenTheory** articles, and replay standard OpenTheory articles back into Isabelle/HOL through Isabelle's own kernel.

<div class="hero-actions" markdown="1">
[Getting Started](guides/getting-started.md){ .button .primary }
[Exporting](guides/exporting.md){ .button }
[Importing](guides/importing.md){ .button }
[Article Format](reference/article-format.md){ .button }
</div>

</div>

## What it does

`isabelle_bridge` is a standalone **Isabelle2025-2** component built in Isabelle/Scala and Isabelle/ML. It adds two tools to the `isabelle` CLI:

| Tool | Direction | Purpose |
|---|---|---|
| `isabelle opentheory_export` | Isabelle/HOL $\to$ OpenTheory | Exports statements or recorded proofs (`record_proofs=2`) from built sessions as self-contained OpenTheory v6 articles, with JSON provenance and oracle/axiom exclusion reports. |
| `isabelle opentheory_import` | OpenTheory $\to$ Isabelle/HOL | Replays standard OpenTheory v5/v6 articles through Isabelle's kernel (no oracles, no new raw axioms), producing checked `.thy`, `.art`, and `.json` artifacts. |

## Key properties

- **Native Isabelle/Scala decoding**: reads Isabelle's own `export_theory` and `export_proofs` databases directly via `Export_Theory`, without re-parsing `.thy` files or maintaining an external parser.
- **Fail-closed auditing**: before emitting articles, a read-only heap audit (`src/derivation_audit.ML`) inspects transitive oracle histories, `typedef` inhabitation witnesses, and type-class/arity derivations. Theorems depending on oracles or unsupported axioms are excluded and recorded in the sidecar JSON.
- **Two export tiers**: export lightweight statement articles with full provenance (`opentheory_export_tier=statements`) or full step-by-step proof articles with bounded dictionary sharing (`opentheory_export_tier=proofs`).
- **Kernel-checked reverse replay**: the `OpenTheory_Import` theory and `opentheory_article` command check every inference rule with Isabelle's kernel, supporting custom type/constant mappings, conservative constant definitions, and locale-scoped parameters and assumptions.
- **Isolated Isabelle user home**: `scripts/isabelle.py` runs every command with `HOME` and `USER_HOME` pointed at `.cache/isabelle-home`, so your personal `~/.isabelle` heaps and settings are never modified.

## Where to go next

- **New to `isabelle_bridge`?** Start with [Getting Started](guides/getting-started.md) to verify your Isabelle2025-2 installation, build the component, and run your first export and import.
- **Exporting theories or proofs?** Read [Exporting Isabelle/HOL](guides/exporting.md) and the [Extended Article Format](reference/article-format.md) specification.
- **Replaying external OpenTheory packages in Isabelle?** Read [Importing OpenTheory](guides/importing.md) and [CLI & ML API](reference/cli-and-api.md).
- **Working on the component itself?** See [Testing & Contributing](contributing/development.md).
