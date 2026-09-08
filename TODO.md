# Project TODO: AM #P-Completeness Formalization

## What we have proven (informal + Lean)

### Informal (proof.md)

- #⋃℘ is in #P (membership verifiable in polynomial time)
- #VERTEX-COVER ≤ #⋃℘ via: given G=(V,E), set Sⱼ = V \ eⱼ for each edge eⱼ
  - T is a vertex cover ↔ T ∉ ⋃ⱼ ℘(Sⱼ)
  - #vertex covers = 2^|V| − |⋃ⱼ ℘(Sⱼ)|
- Therefore #⋃℘ is #P-complete
- Reference for #VERTEX-COVER being #P-hard: Greenhill (2000)

### Lean (CountUnionFamilyPowersetsProof/Basic.lean)

- `IsVertexCover edges T` — definition
- `unionComplementPowersets V edges` — definition of ⋃ ℘(V \ e)
- `unionComplementPowersets_subset` — all elements lie in V.powerset
- `isVertexCover_iff_not_mem_unionComplementPowersets` — the KEY bijection
- `vertexCovers_disjoint` — vertex covers and union are disjoint in V.powerset
- `vertexCovers_union_eq` — together they partition V.powerset
- `counting_equation` — #vertex covers + |⋃ ℘(V \ e)| = 2^|V|

## What we want to prove next

### Goal: exact AM scoring is #P-complete

**Claim**: Computing the total analogical set score is #P-hard.

**Proof strategy**: Show #⋃℘ ≤ exact-AM-scoring via explicit database construction:

Given {S₁,...,Sₖ} ⊆ [n-1] (a #⋃℘ instance), construct:

- τ = {0,...,n} (add one fresh feature `n`)
- d₀: features = {0,...,n-1}, outcome = 0 (one class-0 exemplar)
- dᵢ: features = Sᵢ ∪ {n}, outcome = 1 (k class-1 exemplars)

Key facts to verify:

- A = {0,...,n-1} ∈ M_A (deterministically homogeneous: σ(A) = {d₀} only)
- Bᵢ = Sᵢ ∪ {n} ∈ M_A (deterministically homogeneous: σ(Bᵢ) ⊆ {dⱼ | Sᵢ ⊆ Sⱼ})
- H(A) = {A ∩ Bᵢ} = {Sᵢ} (exactly the #⋃℘ input family)
- c_A = 2ⁿ − |⋃ᵢ ℘(Sᵢ)| (readable from the AM score)

This gives #⋃℘ ≤ exact-AM, so combined with Basic.lean: exact-AM is #P-hard.

## Lean formalization plan

### Step 1: Core data structures (new file: AM/Basic.lean)

```lean
structure Exemplar (α β : Type*) where
  features : Finset α
  outcome  : β

-- A database is a Finset of exemplars
abbrev Database (α β : Type*) := Finset (Exemplar α β)
```

### Step 2: The five core AM functions (AM/Functions.lean)

```lean
-- Match set: M = { τ ∩ d.features | d ∈ D }
def matchSet (τ : Finset α) (D : Database α β) : Finset (Finset α) :=
  D.image (fun d => τ ∩ d.features)

-- θ: partition D by which element of M they produce
def θ (τ : Finset α) (D : Database α β) (a : Finset α) : Finset (Exemplar α β) :=
  D.filter (fun d => τ ∩ d.features = a)

-- σ: support — all exemplars whose features contain m
def σ (D : Database α β) (m : Finset α) : Finset (Exemplar α β) :=
  D.filter (fun d => m ⊆ d.features)

-- κ: disagreement between two exemplars
def κ (r s : Exemplar α β) : ℕ := if r.outcome ≠ s.outcome then 1 else 0

-- δ: total disagreement in σ(m)
def δ (D : Database α β) (m : Finset α) : ℕ :=
  (σ D m ×ˢ σ D m).sum (fun (r, s) => κ r s)
```

### Step 3: Homogeneity (AM/Homogeneity.lean)

```lean
-- m is homogeneous if it has non-empty support and all supersets with
-- non-empty support have the same disagreement count
def IsHomogeneous (τ : Finset α) (D : Database α β) (m : Finset α) : Prop :=
  (σ D m).Nonempty ∧
  ∀ n ∈ τ.powerset, m ⊆ n → (σ D n).Nonempty → δ D n = δ D m

-- Deterministic homogeneity: homogeneous with δ = 0
def IsDeterministicallyHomogeneous (τ : Finset α) (D : Database α β) (m : Finset α) : Prop :=
  IsHomogeneous τ D m ∧ δ D m = 0

-- The analogical set A ⊆ L = τ.powerset
def analogicalSet (τ : Finset α) (D : Database α β) : Finset (Finset α) :=
  τ.powerset.filter (IsHomogeneous τ D)
```

### Step 4: Scoring (AM/Score.lean)

```lean
-- outcome vector: count of each outcome in a set of exemplars
-- (simplest case: two outcomes, represented as ℕ × ℕ)

-- Total analogical set score (Theorem 1 from the paper):
-- tot = Σ_{p ∈ A} score(σ(p)) = Σ_{x ∈ M} c_x · score(θ(x))
-- where c_x = |{p ∈ ℘(x) | p is homogeneous}|
def c (τ : Finset α) (D : Database α β) (x : Finset α) : ℕ :=
  (x.powerset.filter (IsHomogeneous τ D)).card
```

### Step 5: Key lemmas needed

- `σ_antitone`: m ⊆ n → σ(D)(n) ⊆ σ(D)(m) (σ is antitone on L)
- `θ_partition`: θ partitions D (Proposition 1 from paper — already proved informally)
- `σ_eq_union_θ`: σ(p) = ⋃\_{p ⊆ x, x ∈ M} θ(x) (Proposition 2 from paper)
- `representation_theorem`: tot = Σ\_{x ∈ M} c_x · score(θ(x)) (Theorem 1)

### Step 6: The hardness reduction (AM/Hardness.lean)

```lean
-- Construct the specific database encoding a #⋃℘ instance
def encodeInstance (n : ℕ) (family : Finset (Finset (Fin n))) :
    Finset α × Database (Fin (n+1)) (Fin 2) := ...

-- Key lemma: H(A) = family in the constructed instance
-- Key lemma: c_A in the constructed instance = 2^n - |⋃ ℘(Sᵢ)|
-- Main theorem: exact-AM-scoring is #P-hard
```

## File structure

```
CountUnionFamilyPowersetsProof/
  Basic.lean          ✅ DONE — #⋃℘ is #P-complete
  AM/
    Basic.lean        ✅ DONE — Exemplar, Database, lattice L=℘(τ)
    Functions.lean    ✅ DONE — matchSet, θ, σ, κ, δ; Props 1+2
    Homogeneity.lean  ✅ DONE — IsHomogeneous, IsDetermHomogeneous, analogicalSet A
    Score.lean        ✅ DONE — outcomeCount, c_x coefficients, totalScore, totalScoreA
    Propositions.lean ✅ DONE — key aux lemmas + Theorem 1 (representation_theorem) proved
    Hardness.lean     ⚠ PARTIAL — database construction + structural lemmas done;
                                  hardness theorem statement is placeholder (trivial sorry)
```

## Remaining work (Propositions.lean + Hardness.lean)

### Propositions.lean: Theorem 1 (representation_theorem)

Need to prove `totalScoreA τ D o = totalScore τ D o` via double-counting.
Key Lean tactic: `Finset.sum_comm'` or `Finset.sum_sigma'` to swap the sum over
(p ∈ A, d ∈ σ(p)) into a sum over (x ∈ M, d ∈ θ(x)) weighted by c*x.
The auxiliary lemmas `mem*σ_iff_subset_inter`and`c_eq_card_homogeneous_subsets`
are proven and provide the key bijections.

### Hardness.lean: exact_AM_scoring_is_hard

Need to prove the actual inequality:
c (testExemplar n) (encodeDatabase n family) (embedFin Finset.univ) =
2^n − (unionComplementPowersets Finset.univ (family.image (fun S => Finset.univ \ S))).card

This requires:

1. Showing homogeneous subsets of x_A = embedFin Finset.univ in the constructed database
   correspond exactly to vertex covers of the complement-edge graph.
2. Applying counting_equation from Basic.lean.
3. Combining with representation_theorem to get the reduction.

## Key references

- Johnsen & Johansson (2005): "Efficient Modeling of Analogy"
  - §3: definitions of L, M, θ, σ, δ, homogeneity, A
  - §4: Propositions 1+2, Theorem 1 (representation theorem)
  - §4.3: Monte Carlo for c_x (because #⋃℘ is hard)
- Greenhill (2000): #VERTEX-COVER is #P-hard
- Valiant (1979): introduced #P
- Toda (1991): PH ⊆ P^#P

## Notes

- `open Classical` is used in Basic.lean to avoid `DecidablePred (IsVertexCover)`.
  In the AM files, homogeneity will have the same issue. Accept this for now.
- The lattice L = ℘(τ) is a Boolean algebra; Mathlib's `BooleanAlgebra` typeclass
  applies, but we work with `Finset` concretely rather than through the abstraction.
- σ antitone on L is key for many proofs; prove it early as a standalone lemma.
- The hardness reduction uses `Fin (n+1)` for the feature type and `Fin 2` for outcomes.

## Bugs to File

1. Lake — file with leanprover/lean4 (Lake lives there)

Lake's LEAN_CC mechanism only works with Mach-O binaries, not shell scripts, so you can't use a wrapper to intercept the clang invocation. More importantly, Lake passes MACOSX_DEPLOYMENT_TARGET=99.0 when calling the Lean toolchain's clang — that's almost certainly a bug (it's intended to be an internal sentinel value, but it causes link failure on systems where clang validates it). The issue title would be something like: "lake exe generate-docs fails on macOS: MACOSX_DEPLOYMENT_TARGET=99.0 + ARG_MAX overflow with large Mathlib-importing executables".

2. LLVM — the @file parser limit is a Lake/Lean issue to work around. The LLVM response-file parser silently truncating at ~1.4 MB is arguably an LLVM bug too, but it's a downstream consequence of (1): if Lake used a sensible deployment target or used ld64.lld's -filelist option instead of a flat command line, this would never be hit. Filing with LLVM is lower priority.

The primary actionable bug to file is with Lake. The core ask: when the object-file list for a link step exceeds ARG_MAX, Lake should automatically write a response file and pass it to the linker, rather than constructing a single command line longer than the OS allows. This is a known class of problem (CMake, Cargo, and most other build systems handle it transparently). The GitHub issue would land in leanprover/lean4 under the Lake component.

## Generating integrated prose/Lean documentation

**Goal:** have prose and machine-checked Lean live in the same source files,
producing a readable document — rather than keeping `blueprint/src/content.tex`
and the `.lean` files in sync by hand.

### Approaches investigated

**LeanBlueprint (current approach)**
Prose in `blueprint/src/content.tex`, declarations linked via `\lean{}`.
Produces a good-looking PDF.
Downside: prose and code are in separate files; they can drift out of sync.

**Verso (investigated, removed)**
Official HTML generator from the Lean core team.
Produces interactive HTML with hoverable types and proof states.
Removed due to two interlocking bugs on macOS:

- Lake sets `MACOSX_DEPLOYMENT_TARGET=99.0` when invoking the toolchain's clang;
  that sentinel value causes the link step to fail with exit code 255.
- The resulting link command for a Mathlib-importing executable exceeds macOS
  ARG_MAX (1 MB); passing object files via an LLVM @file response file silently
  truncates above ~1.4 MB.
  A workaround exists (batch llvm-ar archive + manual link), but it's fragile.
  The rendered HTML was also less readable than the blueprint PDF.
  → Should file a bug with leanprover/lean4 (Lake component); see "Bugs to File".

**Alectryon + LeanInk (investigated, not viable)**
Literate proof tool from the Coq ecosystem; Lean 4 support requires LeanInk.
LeanInk is archived at Lean 4.6.0-rc1 and cannot be built against Lean 4.29.1
without rewriting ~15+ internal API call sites.
Even when it works on standalone 4.6.0 files, the LaTeX output is poor:
`/- -/` comment delimiters are rendered as syntax-highlighted code tokens rather
than clean prose paragraphs.
→ Not viable for this project.

**LiterateLean (`tani/literate-lean`, v1.1.1, updated 2026-03-12)**
A Lean 4 syntax extension that inverts the Alectryon model: prose is the default;
Lean code lives in fenced ` ```lean ``` ` blocks. The source file is valid
Markdown, so `pandoc` can render it directly to PDF or HTML without any separate
build step. Supports Lean 4.29.0 (compatible with this project).

Pro: single source of truth; pandoc PDF rendering is clean (prose, headings,
code blocks styled separately); compatible with current toolchain.
Con: no proof-state annotations in the output (unlike Verso/Alectryon); the
fenced-block syntax is less natural for a heavily mathematical file; Unicode
in code blocks requires `--pdf-engine=xelatex` and a fallback font.

Demo PDF generated at `/tmp/literatelean_demo/demo.pdf`.
→ Promising but not yet integrated into this project.

### Current status

Sticking with LeanBlueprint PDF for now. If the prose/code sync problem becomes
painful, LiterateLean is the most viable single-source option.

## TODO List

- Add as many references to previous publications as possible
- [DONE] QAM implementation in some DSL for quantum computing
  → `qam/` (Qiskit): superposition over supracontexts + Born-rule squaring,
    verified against classical AM. See also `sampling/` for classical exact
    samplers and `sampling/JVV.md` for why efficient exact sampling hits the
    #P wall (NP=RP) — the reconciliation with this repo's hardness proof.
- [PARTIAL] Use special FCA algo to come up with lattice (with no counts)
  → the FCA bridge is formalized (`AM/Concepts.lean`: distinct supracontexts =
    formal concepts, N = #concepts) and a distributed-lattice enumeration with
    multiplicities is demonstrated (`sampling/bio_samplers.py:distributed_supracontexts`,
    cost ~N not 2^n). A polynomial-delay concept-enumeration (Next-Closure) to
    replace the 2^{block} sub-lattice scan is the remaining piece.
-
