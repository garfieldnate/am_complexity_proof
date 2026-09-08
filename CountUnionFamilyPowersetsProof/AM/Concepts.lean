import CountUnionFamilyPowersetsProof.AM.Distributed

set_option linter.style.openClassical false
open Classical

/-!
## Analogical Modeling — The FCA bridge (blueprint Chapter 7)

Identifies the distinct supracontexts with the formal concepts of the context
`K = (D, τ, ∋)` (objects = exemplars `D`, attributes = features in `τ`,
incidence `d I f ↔ f ∈ d.features`).  The engine is the Galois connection
between the support map `σ` (attributes → objects) and the `intent` map
(objects → attributes).

Key results:
- `galois`                 : `X ⊆ σ(B) ↔ B ⊆ intent(X)`   (the adjunction)
- `isExtent_σ`             : every `σ(m)` is a closed object set (an extent)
- `image_σ_eq_extents`     : the supracontexts are exactly the extents
- `isConcept_iff`          : a concept is determined by its extent
- `N_eq_card_concepts`     : `N` = number of formal concepts with non-empty extent
-/

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-! ### The intent operator and the Galois connection -/

/-- `intent τ X` = the features within `τ` shared by every exemplar in `X`
    (the object-derivation `X ↦ X'` of FCA).  For `X = ∅` this is all of `τ`. -/
def intent (τ : Finset α) (X : Finset (Exemplar α β)) : Finset α :=
  τ.filter (fun f => ∀ d ∈ X, f ∈ d.features)

lemma mem_intent {τ : Finset α} {X : Finset (Exemplar α β)} {f : α} :
    f ∈ intent τ X ↔ f ∈ τ ∧ ∀ d ∈ X, f ∈ d.features :=
  Finset.mem_filter

lemma intent_subset (τ : Finset α) (X : Finset (Exemplar α β)) : intent τ X ⊆ τ :=
  Finset.filter_subset _ _

/-- **Galois connection.**  The support map `σ` (attributes → objects) and the
    `intent` map (objects → attributes) are adjoint: for `X ⊆ D` and `B ⊆ τ`,
    `X ⊆ σ(B) ↔ B ⊆ intent(X)`.  Both sides say every exemplar in `X` has every
    feature in `B`. -/
theorem galois {τ : Finset α} {D : Database α β} {X : Finset (Exemplar α β)}
    {B : Finset α} (hX : X ⊆ D) (hB : B ⊆ τ) :
    X ⊆ σ D B ↔ B ⊆ intent τ X := by
  constructor
  · intro h f hf
    rw [mem_intent]
    refine ⟨hB hf, fun d hd => ?_⟩
    exact (mem_σ.mp (h hd)).2 hf
  · intro h d hd
    rw [mem_σ]
    refine ⟨hX hd, fun f hf => ?_⟩
    exact (mem_intent.mp (h hf)).2 d hd

/-! ### Extents (closed object sets) -/

/-- `X` is an **extent** (closed object set) if it equals the support of its own
    intent: `σ(intent(X)) = X`.  Equivalently, `X` is the extent of a formal
    concept. -/
def IsExtent (τ : Finset α) (D : Database α β) (X : Finset (Exemplar α β)) : Prop :=
  σ D (intent τ X) = X

/-- Every supracontext `σ(m)` (for `m ⊆ τ`) is an extent: the image of `σ`
    consists of closed sets.  This is the closure property of the Galois
    connection (`σ ∘ intent ∘ σ = σ`). -/
theorem isExtent_σ {τ : Finset α} {D : Database α β} {m : Finset α} (hm : m ⊆ τ) :
    IsExtent τ D (σ D m) := by
  have hXD : σ D m ⊆ D := Finset.filter_subset _ _
  have h1 : m ⊆ intent τ (σ D m) := (galois hXD hm).mp (Finset.Subset.refl _)
  have hle : σ D (intent τ (σ D m)) ⊆ σ D m := σ_antitone h1
  have hge : σ D m ⊆ σ D (intent τ (σ D m)) :=
    (galois hXD (intent_subset τ (σ D m))).mpr (Finset.Subset.refl _)
  exact Finset.Subset.antisymm hle hge

/-- **The supracontexts are exactly the extents.**  The image of `σ` over the
    lattice `L = ℘(τ)` equals the set of closed object sets of `K`. -/
theorem image_σ_eq_extents (τ : Finset α) (D : Database α β) :
    (lattice τ).image (σ D) = D.powerset.filter (IsExtent τ D) := by
  ext X
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset, mem_lattice]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨Finset.filter_subset _ _, isExtent_σ hm⟩
  · rintro ⟨_, hExt⟩
    exact ⟨intent τ X, intent_subset τ X, hExt⟩

/-! ### Formal concepts -/

/-- A **formal concept** of `K`: a pair `(X, B)` with `X` the extent, `B` the
    intent, mutually derived (`σ(B) = X` and `intent(X) = B`). -/
def IsConcept (τ : Finset α) (D : Database α β)
    (X : Finset (Exemplar α β)) (B : Finset α) : Prop :=
  X ⊆ D ∧ B ⊆ τ ∧ σ D B = X ∧ intent τ X = B

/-- A concept is **determined by its extent**: `(X, B)` is a concept iff `X` is a
    closed object set and `B = intent(X)`.  Hence concepts biject with extents. -/
theorem isConcept_iff {τ : Finset α} {D : Database α β} {X : Finset (Exemplar α β)}
    {B : Finset α} :
    IsConcept τ D X B ↔ X ⊆ D ∧ B = intent τ X ∧ IsExtent τ D X := by
  constructor
  · rintro ⟨hXD, _, hσ, hint⟩
    refine ⟨hXD, hint.symm, ?_⟩
    change σ D (intent τ X) = X
    rw [hint]; exact hσ
  · rintro ⟨hXD, hB, hExt⟩
    subst hB
    exact ⟨hXD, intent_subset τ X, hExt, rfl⟩

/-! ### The count: N = number of formal concepts with non-empty extent -/

/-- The formal concepts of `K` with non-empty extent, as extent/intent pairs. -/
noncomputable def nonemptyConcepts (τ : Finset α) (D : Database α β) :
    Finset (Finset (Exemplar α β) × Finset α) :=
  (D.powerset.filter (fun X => IsExtent τ D X ∧ X.Nonempty)).image
    (fun X => (X, intent τ X))

/-- The pairs in `nonemptyConcepts` are exactly the formal concepts with
    non-empty extent — the definition is faithful. -/
theorem mem_nonemptyConcepts {τ : Finset α} {D : Database α β}
    {p : Finset (Exemplar α β) × Finset α} :
    p ∈ nonemptyConcepts τ D ↔ IsConcept τ D p.1 p.2 ∧ p.1.Nonempty := by
  simp only [nonemptyConcepts, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨X, ⟨hXD, hExt, hne⟩, rfl⟩
    exact ⟨isConcept_iff.mpr ⟨hXD, rfl, hExt⟩, hne⟩
  · rintro ⟨hc, hne⟩
    obtain ⟨hXD, hB, hExt⟩ := isConcept_iff.mp hc
    exact ⟨p.1, ⟨hXD, hExt, hne⟩, Prod.ext_iff.mpr ⟨rfl, hB.symm⟩⟩

/-- **The FCA bridge.**  `N` — the number of distinct non-empty supracontexts —
    equals the number of formal concepts of `K` with non-empty extent.  This is
    the exact identity (not an analogy) that lets the FCA average-case theory
    for the number of concepts transfer directly to the distributed lattice. -/
theorem N_eq_card_concepts (τ : Finset α) (D : Database α β) :
    N τ D = (nonemptyConcepts τ D).card := by
  have hcard : N τ D = (D.powerset.filter (fun X => IsExtent τ D X ∧ X.Nonempty)).card := by
    unfold N supracontexts
    rw [image_σ_eq_extents]
    congr 1
    ext X
    simp only [Finset.mem_filter, Finset.mem_powerset]
    tauto
  have hinj : Function.Injective
      (fun X : Finset (Exemplar α β) => (X, intent τ X)) := by
    intro a b h
    exact (Prod.ext_iff.mp h).1
  rw [hcard, nonemptyConcepts, Finset.card_image_of_injective _ hinj]
