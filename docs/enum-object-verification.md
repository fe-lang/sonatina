# Enum object verification

This is the contract for local enum verification at Standard and Full. The
forward analysis in `crates/verifier/src/verify/function/enum_proofs/` implements
guarded references, immutable value snapshots, mutable objects and exposure in
one dataflow. It replaces the producer-pattern checker and reverse freshness
walk; read queries do not consult either former mechanism.

## Contract

An enum payload reference is a **view**: a typed location together with the
ancestor variants that must be active when its contents are read. `enum.proj`
adds an ancestor guard, an assumed one when it projects the result of an
`enum.assert_variant_ref` for the asserted variant. `obj.proj` and `obj.index`
preserve existing guards.
Address formation is permitted before initialization, so constructing an enum
with `enum.set_tag`, projections and field stores remains legal.

At each covered read, all applicable guards must hold and the demanded subtree
must be initialized. An assumed guard holds, and makes the subtree within its
payload readable. A scalar read does not demand initialized sibling fields.
A whole product read demands all its children. A whole enum read demands its
tag and the fields of its active variant, including nested enums. Every local
reference carrier preserves this obligation, including phis, SSA aggregates,
enum payloads and memory-held references.

Initialization means enum payload readability. This is not a general check of
scalar definedness, lifetime, bounds or borrowing. In particular,
ordinary whole object loads outside guarded views retain their existing local
verification contract, but transport the source's known initialization state;
copying an uninitialized object cannot manufacture initialized payload facts.
Scalar SSA results follow the existing contract after their source
read is checked. Aggregate snapshots retain their source subtree facts. The
concrete tests use defined scalar inputs for claims about executed reads.

A null object reference names no location (`Value::Zero`), and neither does a
reference cell of a `zero` aggregate. Copying, merging, projecting, passing,
returning or storing it as a value is defined; a load, store, tag read or
write, constant initialization, materialization or trusted variant assumption
that needs its location has no defined behavior.
The verifier therefore takes no facts from a null alternative of a
reference: a merge of a null alternative with a defined one has the
defined one's provenance and view certificate. A strict use of a reference that
is null on every path to it is reported and ends the analyzed path, except
a trusted variant assumption, which is contradicted and ends it silently.
This differs from a reference of unresolved provenance, which is still rejected
when used, and from a real cell whose contents are uninitialized, which is still
unproven. Calls are not strict in reference operands. Acceptance is conditional
on the path; it does not license moving a strict use across the condition that
guards it.

`enum.set_tag` selects a variant without initializing its fields. Setting the
same tag preserves established selected-payload facts. Selecting a payloadless
variant creates a complete enum value. A different payload-bearing tag does not
acquire initialized fields merely because the old variant was complete.
`Some -> None -> Some` resurrection is outside the required acceptance envelope.

The payloads of an enum's variants share storage: every variant's fields are
laid out from the same payload offset. A write into one variant's payload,
including a nested enum's tag, leaves every other variant's payload
unreadable, even if its tag is set again afterwards. Fields of the same variant
stay disjoint.

`enum.write_variant` writes the selected fields and tag. `obj.store` writes the
destination subtree. Its initialization effects come from the written value's
shape. Write reference-containment effects follow
the actual overwrite footprint: a tag write does not erase inactive reference
bytes. Loss of logical readability alone cannot remove a may-containment edge.

### Trust and interface boundaries

`enum.assert_variant_ref` is a trusted assumption, including readability of the
selected payload. It does not initialize storage or check a runtime tag;
lowering erases it. Its result aliases its operand. At its program point it
refines the object's state, which later writes and calls can change like any
other fact. A payload view projected from its result for the asserted variant
also carries it: each read through the view assumes the assertion again, after
any call or write, so the view needs no proof that the variant stays active.
A frontend that keeps an enum's variant while a reference into its payload is
held, as Fe's access checker does, asserts it at each payload projection.
Views of the operand, payload views for another variant and reads of the
result itself do not reassert it, and an assertion on a nested enum does not
assert the variants of its ancestors.

`enum.assert_variant` refines an immutable SSA enum value. A copied value remains
a snapshot when its source object changes; references within the snapshot still
refer to mutable objects and retain their own guards.

`enum.extract` has pure value semantics, but its active-variant proof must hold
at the use site. It is not unconditionally speculatable: moving or recomputing
an extraction above a branch or assumption can invalidate that proof.
Pure-value elimination, unused-result removal, and sinking to positions the
extraction dominates remain permitted.

An incoming `objref<T>` has no encoded parent-enum obligation. It predates fresh
allocations in this invocation. Incoming references may alias each other unless
one is `noalias`; a reference recovered later from a holder or opaque call may
alias a fresh local allocation. These are different origins. An unresolved
local origin is never silently reclassified as an imported reference without an
obligation.

Object references have no implicit raw representation. `bitcast` rejects them
in either operand/result type, including references nested by value in structs,
arrays and enum payloads. An aggregate wrapper cannot bypass materialization
and create a raw alias to a private allocation. The check follows value fields,
not raw-pointer pointees, and does not enumerate array elements.

Calls publish their reference-bearing arguments and can mutate the objects
reachable from those arguments or prior external exposure. A `nocapture`
argument (`object-aliasing.md`) is published for the call only: the call can
mutate what it reaches, but after it the objects it alone exposed are private
again, and no exposed object or result holds a reference to them. Preserve facts and
reference cells in fresh private objects that the call cannot reach. Incoming
and opaque imported roots are externally accessible even without a local
materialization, except a `noalias` argument (`object-aliasing.md`): like a
fresh private object, it is reached from outside only once the function
publishes it, and it overlaps no other root. Apply this same accessibility rule
to mutable object facts, cached view contents, ancestor guards and saved tag
observations.

A call can derive typed subobject references from accessible objects even when
the caller has never formed those projections. Retain these alternatives and
their ancestor guards in returned values and replaced reference cells. Include
existing accessible references in immutable aggregates and in reference cells;
the SSA name that first formed an alias need not remain bound. Unknown local
inputs remain unknown local provenance. Genuine external alternatives retain
the imported-reference contract. Hidden dereferences
inside opaque callees and the truth of imported assumptions are outside this
local proof. Passing a not-yet-initialized field to an initializing helper is
permitted; ordinary signatures do not express the stronger contract needed to
check such a call interprocedurally. The call is trusted to write the objects
it is passed, except through a `readonly` argument (`object-aliasing.md`),
which nothing writes through. An argument names its object on every path, so
the write goes through the argument: to its own view, and to an object only
where the argument names no other. A call does not write an object it reaches
only through earlier exposure: a path that never exposed the object leaves it
as it was, and so may any other.

Raw loads recover references only from externally accessible typed objects and
retained aliases, using the same finite subobject vocabulary as calls. They do
not import initialized enum values. Computing a recovered or unsupported value
does not publish an unrelated private allocation. An unsupported producer keeps
unknown local provenance until proven otherwise; it is not an imported root.
Calls and interfering raw writes reconstruct possible reference-cell contents
from the capabilities available before the effect, keeping guards and private
allocation separation. Imported holders remain externally accessible, so later
stores into them publish contained references.

`obj.from_ptr` views the memory at a pointer as a recovered reference, with
one difference: its candidates keep the guards of local objects only. A local
object gets a raw address only once exposed, so a raw view of its payload
keeps the payload's obligation. A payload of an incoming or imported object is
imported memory to the view, as it is to a callee viewing the same pointer, so
inlining that callee adds no obligation.

Recovered references enumerate accessible local candidates separately from
their external alternative. Only those explicit candidates can alias a local
allocation; the external alternative is not a wildcard for private locals.
External alternatives and incoming roots may alias one another. Unresolved
provenance remains a separate unknown contributor that can alias any object.

Materialization exposes the entire allocation, including siblings. Raw accesses
remain subject to the existing raw-memory contract. A checked bounded write
directly into an independent raw allocation is disjoint. Derived pointers and
unknown or oversized ranges do not obtain this exception without a proof.

## Instruction and carrier inventory

The semantic dispatcher must explicitly classify every instruction with a
reference-bearing operand/result, an enum read, or a possibly interfering effect.
An unsupported producer yields unknown local provenance, not an empty view.

| Family | Required behavior |
| --- | --- |
| Function arguments | Import typed boundary values; distinguish preexisting roots from recovered aliases. A `noalias` argument starts unexposed. |
| `obj.alloc` | Allocate a fresh, uninitialized instance. |
| `enum.proj`, `obj.proj`, `obj.index` | Derive a typed view, preserving and extending guards; a payload of an asserted reference takes an assumed guard. |
| `enum.assert_variant_ref` | Refine current object state; preserve identity and existing ancestor guards; mark the result asserted. |
| `obj.load` | Query the cell read; copy value state and stored reference views. |
| `enum.get_tag` | Query ancestor guards and tag readability; create a saved tag observation. It does not demand the enum's payload. |
| `obj.store` | Transfer value state into the written subtree; update reference cells. |
| `enum.set_tag`, `enum.write_variant` | Apply tag and selected-payload effects with distinct write footprints. |
| `insert_value`, `extract_value` | Transport the selected immutable child, including guarded references. |
| `enum.make`, `enum.extract` | Construct/query immutable enum state; transport references within selected payloads. |
| `enum.tag`, `enum.is_variant`, `enum.assert_variant` | Observe/refine immutable value state. |
| `phi` | Substitute every incoming value on its predecessor edge before merging. |
| `const.ref`, `const.proj`, `const.index`, `const.load` | Transport typed constant shapes; do not fabricate mutable local aliases. |
| `obj.materialize.stack` | Seed exposure, followed by containment closure. |
| `call`, `return` | Publish reachable reference-bearing values at the interface boundary, lending `nocapture` arguments for the call only; calls invalidate mutable guarantees. |
| `bitcast` | Reject by-value object-reference contents before semantic analysis; raw pointers retain their ordinary cast rules. |
| Raw loads and other opaque producers | Retain possible local aliases/guards in reference-bearing results. |
| `obj.from_ptr` | Recover a view like a raw load, keeping only local candidates' guards. |
| Raw stores/copies and other memory writes | Publish reference-bearing stored values and invalidate potentially affected facts. |
| Other instructions | Require explicit proof of irrelevance to enum state/reference transport, or apply the conservative opaque rule. |

## Finite abstract domain

The production solver is a forward analysis over a finite sparse product, not a
set of complete execution paths. Keep `NoFlow` separate from reachable unknown
state. Define `a <= b` to mean that `b` represents at least all states represented
by `a`; a join must overapproximate both operands.

The finite vocabulary is derived from the validated function and its types:

- Allocation identities use `Recent(site)` and, when an allocation executes
  again, `Summary(site)`. Nonrepeating sites remain singleton recent instances.
  Incoming roots, summaries of nested incoming references, and opaque alternatives
  have distinct identities. There are at most two local identities per allocation
  site, regardless of iteration count. Nested incoming references use per-type
  summary roots to keep recursive reference types finite; these roots do not
  permit strong heap updates.
- A location is an identity and a type-correct path within its allocation.
  Paths contain product fields, enum payload fields, and array indices. By-value
  recursive types are already invalid IR. Reference dereference selects another
  allocation; it does not extend the first allocation's structural path.
- Array indices use constants occurring in accesses, symbolic SSA indices, or
  an unknown-index summary. Equal numeric constants normalize across widths.
  Never enumerate an array merely because its declared length is large. Array
  default summaries describe physical storage; symbolic-index entries describe
  selected-view guarantees. A failed index query is not itself a write footprint.
  Joins preserve that distinction instead of inferring effects from sparse keys.
- Materialize paths demanded by instructions, their ancestors, and paths
  introduced by substitutions through finite typed access templates. At call
  boundaries also derive by-value structural subobjects of accessible typed
  roots, including enum guards, without requiring matching caller instructions.
  Arrays use one unknown-index alternative regardless of their declared length;
  reference dereferences follow the finite root/containment graph rather than
  recursively unfolding pointee types.
  If a substitution cannot retain a finite exact path, use an overlapping
  summary. Summary operations may lose guarantees; they cannot erase obligations.
- A guarded alternative pairs a possible location with a set of
  `(ancestor location, variant)` guards. Deduplicate repeated guards. Unknown
  targets and unknown local guard provenance are explicit alternatives.
- A literal null object reference (`zero.objref<T>`) is the bottom of the
  reference alternatives. It has no targets, no unknown contributor and no
  equalities, so a join with a defined reference is that reference, view
  certificate included. A strict use of a reference null on every path is
  `NoFlow`.
- Symbolic views are keyed by SSA value and structural child path. They carry
  guarantees about the location denoted by that value on the current path, in
  addition to conservative facts about its candidate allocations. Reference
  cells carry view identities/alternatives, not frozen mutable object facts.

| Component | Join on reachable predecessor states |
| --- | --- |
| Possible targets and guarded alternatives | Union, retaining unknown contributors. |
| Exact-view equalities | Intersection after predecessor substitution. |
| Tags and initialization | Union possible tags; intersect guarantees separately under each possible tag. |
| Reference-cell contents | Union possible guarded views. |
| Exposed allocations | Union, then transitive closure through containment. |
| Saved tag/object relations | Intersection after substitution of both endpoints. |

Type-shaped initialization uses whole-subtree certificates plus sparse child
overrides. A certificate establishes readability, not a particular nested tag;
it keeps the nested tags already known. Each node also records what the
reference cells below it that no override stores hold, separately from its
certificate: no reference, as in `zero` or in a cell nothing wrote, or any
reference, ordered so that a join takes the greater. Neither an assertion nor a
join expands the cells it does not store. A write through a reference of
unknown provenance leaves every cell of the objects it may reach holding any
reference, the cells no override stores included. What a call or exposure
captures follows these contents, never the certificate. An unwritten cell
holds no reference, even where an assertion certifies it readable: that
assertion holds on no execution.

Separately again, each node records whether every path wrote it and the cells
below it that no override stores. A join keeps the record only if both sides
have it, so a cell one path writes and another never does stays possibly
unwritten, whatever the written path put there. Neither an assertion nor a tag
observation writes a cell, and a tag change or a write into another variant's
payload leaves the payload possibly unwritten. A payload that no path can hold
claims no write. A write through a reference of unknown provenance leaves no
cell claiming a write: it may select a variant without writing its payload. A
call or raw write keeps each exposed cell's record, as it may leave the cell as
it was. Code outside the function selects a variant only with its payload
written, as in an imported object, so after it the payload of a variant no path
was in is written. A tag observation or assertion through a reference that may
name several objects narrows each to the variants it can be in, so an object
that cannot be in the observed variant keeps its own. Whatever reads a cell as
a value (a scalar `obj.load`, `enum.extract`, `extract_value`) gives a
reference from a possibly unwritten cell unresolved provenance, alongside the
references the paths that wrote it put there. An aggregate load keeps the
record of each cell, so a field taken from it later reads the same.

Partial writes invalidate/refine affected ancestors and rederive completeness.
At a join of `Some(initialized)` with `None`, both alternatives remain readable;
the Some payload guarantee is conditional on Some, not discarded because None
has no corresponding field. For any variant possible on both sides, retain only
its common guarantees. A possible unknown tag must not disappear at a join.

### Identity, updates and correlation

An exact update requires one concrete location on each represented execution,
with an exact structural path and no summarized allocation multiplicity. A
singleton allocation-site set alone is insufficient. Ambiguous or summary writes
use weak updates for candidate locations and invalidate overlapping must facts.

A store through a multi-target symbolic view can establish a guarantee for that
same view, while only weakly updating its candidate roots. Each predecessor must
first substitute every incoming reference, guard ancestor, alias equality and
observation endpoint together, then retire old names and install new phi values.
Intersect the resulting guarantees afterwards. Otherwise two initialized branch-local allocations
incorrectly lose readability when their references join.

Every possibly aliasing mutation updates/invalidates affected symbolic-view
guarantees as well as allocation facts. Copying a reference into a value or cell
preserves the relevant equality; copying its pointee creates an immutable value
snapshot. Rebinding a phi or allocation result on a loop iteration must not make
an older captured reference equal to the newly bound reference.

Write candidate indexes retain every view fact and select a conservative superset
of affected facts using physical locations, ancestor guard locations, and
correlated anchor/cache paths. Constant array indices and fields of the same
enum variant can be disjoint; symbolic/unknown indices and different variants
must remain possible overlaps. Unknown targets visit every fact. Maintain the
indexes when installing or retiring bindings, rewriting references, and joining
states; an index entry is never an independent proof of initialization or identity.
A reverse binding index also selects the reference SSA/view-fact pairs that name
a retired value in caches, anchors, guards or symbolic paths. Those pairs share
the same reference facts after installation, joins and rewrites. Aggregate and
object contents and saved observations are traversed separately; they may retain
references after their original SSA names stop being used.

Before a repeated allocation, simultaneously rename its previous `Recent` into
`Summary` everywhere: object facts, view alternatives, cell contents, equalities,
exposure and observations. Merge it with existing summary facts conservatively,
then create the new private recent instance. Older objects remain potentially
exposed; no allocation event resets their exposure or proves them initialized.

Containment is a may graph over current physical reference cells. Exact private
overwrites may remove the overwritten edge. Ambiguous writes retain previous
possibilities. Exposure is sticky for an instance and closes transitively over
this graph, handling both store-before-expose and expose-before-store. Raw/opaque
interference can add unknown contents; losing content knowledge cannot prove
the absence of an alias.

Saved tags are immutable values with a separate relation to the current object's
tag. A possible tag write invalidates that relation; a disjoint payload write
does not. Branch refinement requires the relation to survive. Include every
matching explicit case and the default complement when destinations repeat.
Instruction IDs are not dynamic mutation epochs.

## Solver and query boundary

Validate structure, references, arity, local types and required SSA/CFG properties
before semantic dataflow. SSA availability is required at Standard as well as
Full, including disconnected components. Do not assume that computing
dominators validates operand availability. Malformed IR must receive diagnostics
before any semantic transfer uses unchecked type/operand information.

Analysis eligibility depends on the function's validated value types, including
arguments, instruction results and typed constants. Traverse each
type once, following by-value fields and object references. If any of these
types can contain an enum, run the analysis regardless of the instruction that
recovers a reference. Calls, raw loads and future carriers can introduce local
obligations without a local enum projection or tag query. Functions whose typed
object graph contains no enums do not need the object analysis.

Retain the shared CFG policy: real entry plus virtual entries into every block
of a disconnected source SCC; dead-to-live edges do not affect live analysis.
Each entry receives its boundary state. Other blocks start at `NoFlow`. Join
actual edge states and iterate monotone transfers. Assertions restrict admissible
states; they are not memory writes. A proven contradiction with the asserted
variant produces instruction-level `NoFlow` for both object and immutable
assertions. Stop subsequent transfers, successor propagation and read diagnostics
on that path. An unknown tag or missing initialization proof is not a proven
contradiction. Structural/type/SSA checks still cover the entire function, and
read diagnostics before the assertion remain. Emit read diagnostics only after
convergence.

Every covered use receives one of:

```text
NoLocalEnumObligation
Proven
Unproved { missing_guard | uninitialized_subtree | unknown_local_provenance }
```

A missing map entry is an implementation error, never an acceptance result.
`NoLocalEnumObligation` requires affirmative classification under the interface
contract. Unknown local provenance yields `Unproved`. Any precision bound must
lose facts conservatively and terminate deterministically.

## Validation and cutover gates

The independent concrete model uses fresh dynamic object identities, nested
storage, guarded references, immutable copies and explicit execution paths.
Assertions filter its executions without initializing memory, at the assertion
and at each read through a view it assumes. Bounded exploration
reports exhaustion separately; an unexplored path is not evidence of safety.

Maintain separate checks for:

1. Rejection of invalid covered reads in every modeled execution.
2. Acceptance of the documented supported forms and transformations.
3. Model self-tests, join laws, transfer monotonicity and worklist-order invariance.

The matrix includes unwritten/inactive payloads through each carrier, incoming
versus recovered roots, private/transitive/exposed holders and overwrite order,
nested same/different tags, partial and whole writes, conditional joins, snapshots,
saved observations, repeated allocations with retained older references, raw
write bounds, calls, disconnected CFGs and malformed input. Mutating the analysis
to drop a guard, invalidation, join contributor or older exposure must fail a
distinguishing test. Passing a bounded model is not a completeness theorem.

Stages are contract/model, validated views, object state/interference, one
production cutover, then integration/review. Retain all existing regressions.
Before committing production changes run nightly formatting, strict workspace
Clippy, all workspace/all-feature tests and doctests, and
`cargo run -p sonatina-filecheck`. Before publication run the Fe regressions and
release nextest suite against the replacement, plus verifier scaling with
independently varied objects, loads, aliases, nesting and CFG size. Downstream
restacking follows validation of the replacement.
