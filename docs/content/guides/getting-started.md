# Getting Started

This guide walks through installing prerequisites, building the `isabelle_bridge` component in an isolated Isabelle home, exporting your first Isabelle/HOL theory, and replaying a standard OpenTheory article back into Isabelle.

## Prerequisites

- **Isabelle2025-2** installed and available on `PATH` as `isabelle`.
- **Python 3.11+** (or [Pixi](https://pixi.sh/), which manages Python and the documentation environment automatically).

!!! note "Pinned Isabelle release"
    `isabelle_bridge` targets **Isabelle2025-2** (pinned in `scripts/isabelle.py`). Because Isabelle's internal Scala `Export_Theory` API and proof-term format can vary across releases, `scripts/isabelle.py` checks `isabelle version` before running any command and refuses mismatched releases.

## Isolated Isabelle home

Isabelle stores session heaps, export databases, and registered components in `$ISABELLE_HOME_USER` (derived from `HOME`). Every command run through `scripts/isabelle.py` overrides `HOME` and `USER_HOME` to `.cache/isabelle-home` inside the repository and clears any inherited `ISABELLE_SETTINGS_PRESENT` variable.

This guarantees that building sessions with `export_theory=true` or `record_proofs=2` never alters your personal `~/.isabelle` configuration or heaps.

## Step 1: Verify Isabelle and build the component

Clone the repository and build the Isabelle/Scala module:

```sh
git clone https://github.com/Spellbound-Mojo/isabelle_bridge.git
cd isabelle_bridge

# Check that `isabelle` on PATH is Isabelle2025-2
python scripts/isabelle.py check

# Register the component in .cache/isabelle-home and compile lib/isabelle_bridge.jar
python scripts/isabelle.py build
```

With Pixi, the same steps are:

```sh
pixi run isabelle-check
pixi run component-build
```

Once built, `isabelle opentheory_export` and `isabelle opentheory_import` are available through `python scripts/isabelle.py run ...`.

## Step 2: Export an Isabelle/HOL theory

`opentheory_export` reads Isabelle's built export database rather than starting a build implicitly. First build the target session with `-o export_theory=true` (keep `-b` so the heap is retained for the read-only derivation audit):

```sh
python scripts/isabelle.py run build -b -o threads=2 -o export_theory=true HOL
```

Then export one or more theories from that session:

```sh
python scripts/isabelle.py run opentheory_export \
  -O build/articles \
  -t HOL.Orderings \
  HOL
```

This writes two files into `build/articles/HOL/`:

- `HOL.Orderings.art` — self-contained extended OpenTheory v6 article containing all required declarations, type classes, arities, and accepted theorems.
- `HOL.Orderings.json` — structured report with theorem provenance, declaration counts, and any excluded theorems with their exact reasons.

See [Exporting Isabelle/HOL](exporting.md) for exporting entire sessions and full recorded proofs.

## Step 3: Import a standard OpenTheory article

You can replay any standard OpenTheory v5 or v6 `.art` file into Isabelle/HOL using `opentheory_import`. Try it with one of the test fixtures included in the repository:

```sh
mkdir -p /tmp/ot-demo && cd /tmp/ot-demo
python /path/to/isabelle_bridge/scripts/isabelle.py run opentheory_import \
  /path/to/isabelle_bridge/tests/fixtures/import/truth.art \
  Demo_Truth
```

Isabelle checks every rule in the article using its own kernel and writes three files to the current directory:

- `Demo_Truth.thy` — generated Isabelle theory importing `OpenTheory_Import.OpenTheory_Import` and invoking `opentheory_article "Demo_Truth.art"`.
- `Demo_Truth.art` — exact copy of the verified input article.
- `Demo_Truth.json` — SHA-256 digest, byte count, timing, mapping theory, locale, and verification status.

See [Importing OpenTheory](importing.md) for custom symbol mappings, locales, and using `opentheory_article` directly inside your own `.thy` files.
