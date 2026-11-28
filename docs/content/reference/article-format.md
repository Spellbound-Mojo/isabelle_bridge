# Extended Article Format

`isabelle_bridge` uses the official [**OpenTheory Article File Format**](https://www.gilith.com/opentheory/article.html) stack-machine syntax:

- **Import (`opentheory_import` / `opentheory_article`)** supports standard **OpenTheory version 5 and version 6** articles (`version 5` or `version 6`).
- **Export (`opentheory_export`)** emits **extended OpenTheory version 6** articles identified by a versioned pragma right after the header:

```text
6
version
"opentheory.extended.2"
pragma
```

## Extension levels

| Header pragma | Emitted by | Features |
|---|---|---|
| `"opentheory.extended.1"` | Internal writer tests | Core extended commands (`sortedVarType`, `overloadedConst`, `defineClass`, `defineInstance`, `instance`, `ofClass`, `source`). |
| `"opentheory.extended.2"` | `opentheory_export` (`statements` tier) | Adds `classRelation` for explicit type-class subclass witnesses. |
| `"opentheory.extended.3"` | `opentheory_export` (`proofs` tier) | Adds `definitionThm` (retrieving defining equations for previously declared constants/class predicates), retains `defineInstance` and `defineTypeOp` equations, and enables the `Article_Sharing` DAG compression pass. |

## Standard OpenTheory v6 commands

All standard OpenTheory v6 stack commands are used with their standard stack signatures:

- **Stack & dictionary**: `pop`, `nil`, `cons`, `hdTl`, `def`, `ref`, `remove`, `version`, `pragma`
- **Types & terms**: `typeOp`, `opType`, `varType`, `const`, `constTerm`, `var`, `varTerm`, `appTerm`, `absTerm`
- **Inference rules**: `refl`, `assume`, `betaConv`, `absThm`, `appThm`, `eqMp`, `deductAntisym`, `sym`, `trans`, `proveHyp`, `subst`, `axiom`, `thm`
- **Definitions**: `defineConst`, `defineConstList`, `defineTypeOp`

## Extended commands

To represent Isabelle/HOL's type-class system, overloading, and provenance faithfully without erasing sort constraints, extended articles add nine commands to the OpenTheory v6 virtual machine:

| Command | Stack inputs (bottom $\to$ top) | Stack outputs | Meaning |
|---|---|---|---|
| `sortedVarType` | `Q` (name), `L` (list of class names) | `Y` (type) | Constructs a type variable constrained by a sorted list of Isabelle type classes. |
| `overloadedConst` | `Q` (const name), `Y` (scheme type) | `C` (constant) | Declares an overloaded constant schema whose type instances may be defined separately. |
| `defineClass` | `Q` (class name), `L` (superclasses), `L` (parameter consts), `T` (axiom term) | `C` (class predicate) | Defines a type class with its superclass constraints, parameter constants, and class axiom. |
| `defineInstance` | `C` (overloaded const), `L` (type args), `T` (body term) | `H` (defining theorem) | Defines one non-overlapping overloaded instance of a constant. |
| `instance` | `O` (type operator), `L` (list of argument sort lists), `Q` (class name), `H` (witness) | *(none)* | Registers a type-constructor arity witness (`(s1, ..., sn) ty :: cls`). |
| `classRelation` | `Q` (subclass), `Q` (superclass), `H` (witness) | *(none)* | Registers a checked subclass implication (`sub <= sup`, requires `opentheory.extended.2+`). |
| `ofClass` | `Y` (type), `Q` (class name) | `H` (membership theorem) | Derives a type-class membership theorem for `Y :: cls` from registered classes, relations, and arities. |
| `definitionThm` | `C` (constant) | `H` (defining theorem) | Recalls the defining equation of an already-declared constant or class predicate (requires `opentheory.extended.3`). |
| `source` | `L` (`[prover, release, session, theory, theorem]`) | *(none)* | Attaches native provenance metadata to the immediately following `axiom` / `thm`. |

## Naming conventions

### Core mapped symbols

Built-in logical types and constants use canonical OpenTheory names:

- Types: `"bool"`, `"->"`, `"core.itself"`, `"Set.set"`, `"Nat.ind"`
- Constants: `"="`, `"select"`, `"Data.Bool.T"`, `"Data.Bool.F"`, `"Data.Bool.!"`, `"Data.Bool.?"`, `"Data.Bool.?!"`, `"Data.Bool./\\"`, `"Data.Bool.\\/"`, `"Data.Bool.==>"`, `"Data.Bool.~"`, `"Data.Bool.cond"`, `"core.TYPE"`, `"HOL.The"`, `"Set.Collect"`, `"Set.member"`, `"Nat.Suc_Rep"`, `"Nat.Zero_Rep"`
- Universal class: `"HOL.type"`

### Native Isabelle identities

All other types, constants, and classes receive globally stable, session-qualified names independent of importing session or emission order (`Native_Names` in `src/article_writer.scala`):

```text
Isabelle.<release>.<owning_session>.<kind>.<native_name>
```

where `<kind>` is `type`, `constant`, or `class`. Non-ASCII or separator bytes are percent-encoded (`%XX`), while dots inside `<native_name>` are preserved. Class predicate constants are prefixed with `class.`.

### Variable encoding

Article variables live in the global namespace and use injective prefixes to keep Isabelle free variables, schematic variables, and de Bruijn binders distinct:

- Free type/term variable `x` $\to$ `f_<utf8-hex>`
- Schematic variable `(?x, i)` $\to$ `s<i>_<utf8-hex>`
- Term lambda binder at depth `d` $\to$ `b<d>`
- Proof-term free variable `id` $\to$ `p<id>`

## Dictionary sharing (`Article_Sharing`)

In `opentheory.extended.3` (`proofs` tier), `Article_Sharing` streams the writer's token sequence into a typed symbolic DAG before rendering the final `.art` file:

- **Order preservation**: effectful commands (`axiom`, `thm`, `defineConst`, `defineTypeOp`, `pragma`, `overloadedConst`, `defineInstance`, `defineClass`, `instance`, `classRelation`, `source`) retain their exact order and are never deduplicated.
- **Context sensitivity**: commands whose meaning depends on ambient declarations (`ofClass`, `definitionThm`, `sortedVarType`) include the current declaration epoch in their sharing key.
- **Bounded physical dictionary**: virtual handles are allocated to bounded physical dictionary slots (`remove` + `pop` as soon as the final use is emitted) within explicit resource limits (default: 8M nodes, 200M tokens, 512 MiB input, 256 MiB output, 65,536 dictionary slots, 65,536 stack depth).
