import CountUnionFamilyPowersetsProof.AM.Score

set_option linter.style.openClassical false
open Classical

/-!
## Analogical Modeling — Distributed Lattice: soundness and space bounds

Formalizes the load-bearing facts behind the distributed-lattice exact-counting
algorithm (blueprint Chapter 7, "The Distributed Lattice: Space and Time
Savings"), building on `σ` from `AM/Functions.lean` and `lattice` from
`AM/Basic.lean`.

Key results:
- `σ_union`   : σ(s ∪ t) = σ(s) ∩ σ(t)      — product decomposition of support
- `σ_split`   : σ(m) = σ(m ∩ b) ∩ σ(m \ b)  — one feature block versus the rest
- `conservation` : Σ_E mult(E) = 2^|τ|      — lattice positions partition by support
- `card_supracontexts_le_pow_D` : N ≤ 2^|D| — "occurrences, not variables"
- `card_supracontexts_le_pow_features` : N ≤ 2^|τ|
- `compression` : 2^(|τ|-|D|) · N ≤ 2^|τ|    — ρ ≥ 2^{|τ|-|D|} guaranteed
-/

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-! ### Product decomposition of the support -/

/-- **Product decomposition.** `σ` turns unions of patterns into intersections of
    supports: `σ(s ∪ t) = σ(s) ∩ σ(t)`.  This is the algebraic identity behind
    the distributed lattice's recombination step (intersect the subcontext sets
    of the two sub-lattices); its `k`-fold iterate decomposes `L = ℘(τ)` into a
    product of `k` sub-lattices. -/
theorem σ_union (D : Database α β) (s t : Finset α) :
    σ D (s ∪ t) = σ D s ∩ σ D t := by
  ext d
  simp only [mem_σ, Finset.mem_inter, Finset.union_subset_iff]
  tauto

/-- Splitting a pattern by a feature block `b` and its complement decomposes the
    support as an intersection — the two-block product decomposition whose
    iterate over a partition into `k` blocks is exactly the distributed
    lattice. -/
theorem σ_split (D : Database α β) (m b : Finset α) :
    σ D m = σ D (m ∩ b) ∩ σ D (m \ b) := by
  have hm : (m ∩ b) ∪ (m \ b) = m := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [← σ_union, hm]

/-- **Multiplicative counts (two-block factorization).**  For disjoint feature
    blocks `s` and `t`, the number of positions `m ⊆ s ∪ t` with block supports
    `σ(m∩s)=F₁` and `σ(m∩t)=F₂` factors as the product of the per-block counts.
    Together with `σ_union` (intersect the supports) this is exactly the
    "intersect sets, multiply counts" recombination of the distributed lattice
    (`FinalizingProduct.product`); its iterate over a `k`-block partition gives
    the general factorization. -/
theorem mult_factor {s t : Finset α} (hst : Disjoint s t) (D : Database α β)
    (F₁ F₂ : Finset (Exemplar α β)) :
    ((s ∪ t).powerset.filter (fun m => σ D (m ∩ s) = F₁ ∧ σ D (m ∩ t) = F₂)).card
      = (s.powerset.filter (fun a => σ D a = F₁)).card
        * (t.powerset.filter (fun b => σ D b = F₂)).card := by
  have hbs : ∀ {a b : Finset α}, a ⊆ s → b ⊆ t → (a ∪ b) ∩ s = a := by
    intro a b ha hb
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr ha,
        Finset.disjoint_iff_inter_eq_empty.mp (hst.symm.mono_left hb), Finset.union_empty]
  have hbt : ∀ {a b : Finset α}, a ⊆ s → b ⊆ t → (a ∪ b) ∩ t = b := by
    intro a b ha hb
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hb,
        Finset.disjoint_iff_inter_eq_empty.mp (hst.mono_left ha), Finset.empty_union]
  -- the product fiber factors as a product of the per-block fibers
  have hfp : (s.powerset ×ˢ t.powerset).filter (fun p => σ D p.1 = F₁ ∧ σ D p.2 = F₂)
      = (s.powerset.filter (fun a => σ D a = F₁)) ×ˢ
          (t.powerset.filter (fun b => σ D b = F₂)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    tauto
  rw [show (s.powerset.filter (fun a => σ D a = F₁)).card
        * (t.powerset.filter (fun b => σ D b = F₂)).card
      = ((s.powerset ×ˢ t.powerset).filter (fun p => σ D p.1 = F₁ ∧ σ D p.2 = F₂)).card
      from by rw [hfp, Finset.card_product]]
  apply Finset.card_bij (fun m _ => (m ∩ s, m ∩ t))
  · -- maps into the product fiber
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_product] at hm ⊢
    exact ⟨⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, hm.2.1, hm.2.2⟩
  · -- injective: m is recovered as (m∩s) ∪ (m∩t)
    intro m₁ hm₁ m₂ hm₂ h
    simp only [Finset.mem_filter, Finset.mem_powerset] at hm₁ hm₂
    have e1 : m₁ ∩ s = m₂ ∩ s := congrArg Prod.fst h
    have e2 : m₁ ∩ t = m₂ ∩ t := congrArg Prod.snd h
    have d1 : m₁ = m₁ ∩ s ∪ m₁ ∩ t := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hm₁.1]
    have d2 : m₂ = m₂ ∩ s ∪ m₂ ∩ t := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hm₂.1]
    calc m₁ = m₁ ∩ s ∪ m₁ ∩ t := d1
      _ = m₂ ∩ s ∪ m₂ ∩ t := by rw [e1, e2]
      _ = m₂ := d2.symm
  · -- surjective: p ↦ p.1 ∪ p.2
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_product] at hp
    obtain ⟨⟨ha, hb⟩, hF₁, hF₂⟩ := hp
    refine ⟨p.1 ∪ p.2, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.union_subset (ha.trans Finset.subset_union_left)
        (hb.trans Finset.subset_union_right), ?_, ?_⟩
      · rw [hbs ha hb]; exact hF₁
      · rw [hbt ha hb]; exact hF₂
    · change ((p.1 ∪ p.2) ∩ s, (p.1 ∪ p.2) ∩ t) = p
      rw [hbs ha hb, hbt ha hb]

/-! ### Distinct supracontexts and multiplicity -/

/-- The distinct non-empty supracontexts over the lattice `L = ℘(τ)`: the image
    of the support map, keeping only the non-empty supports (empty supports carry
    no exemplars and are pruned by the algorithm). -/
noncomputable def supracontexts (τ : Finset α) (D : Database α β) :
    Finset (Finset (Exemplar α β)) :=
  ((lattice τ).image (σ D)).filter (fun E => E.Nonempty)

/-- Multiplicity of a support value `E`: the number of lattice positions `m` with
    `σ(m) = E`.  Multiplicity-based storage keeps one object per distinct `E`
    instead of one per lattice position. -/
noncomputable def mult (τ : Finset α) (D : Database α β)
    (E : Finset (Exemplar α β)) : ℕ :=
  ((lattice τ).filter (fun m => σ D m = E)).card

/-- `N` — the number of distinct non-empty supracontexts.  The whole savings
    story is governed by this single quantity. -/
noncomputable def N (τ : Finset α) (D : Database α β) : ℕ :=
  (supracontexts τ D).card

/-- **Conservation of positions.**  The fibers of `m ↦ σ(m)` partition `℘(τ)`, so
    the multiplicities of the distinct supports sum to `2^|τ|`.  Hence the
    average multiplicity — the compression ratio `ρ = 2^|τ| / N` — measures
    exactly how much multiplicity-based storage shrinks the lattice. -/
theorem conservation (τ : Finset α) (D : Database α β) :
    ((lattice τ).image (σ D)).sum (mult τ D) = 2 ^ τ.card := by
  have h := Finset.card_eq_sum_card_fiberwise
    (fun x (hx : x ∈ lattice τ) => Finset.mem_image_of_mem (σ D) hx)
  simp only [mult]
  rw [← h, lattice, Finset.card_powerset]

/-! ### Space bounds -/

/-- Every supracontext is a set of exemplars, i.e. a subset of `D`. -/
theorem supracontexts_subset_powerset_D (τ : Finset α) (D : Database α β) :
    supracontexts τ D ⊆ D.powerset := by
  intro E hE
  simp only [supracontexts, Finset.mem_filter, Finset.mem_image] at hE
  obtain ⟨⟨m, _, rfl⟩, _⟩ := hE
  rw [Finset.mem_powerset]
  exact Finset.filter_subset _ _

/-- **Occurrences, not variables.**  `N ≤ 2^|D|`: the number of distinct
    supracontexts is bounded by the data size `|D|` alone, independent of the
    feature count `|τ|`.  This is the formal version of Skousen's observation
    that AM's cost should track the number of occurrences rather than the number
    of variables. -/
theorem card_supracontexts_le_pow_D (τ : Finset α) (D : Database α β) :
    N τ D ≤ 2 ^ D.card := by
  calc N τ D ≤ (D.powerset).card :=
        Finset.card_le_card (supracontexts_subset_powerset_D τ D)
    _ = 2 ^ D.card := Finset.card_powerset _

/-- `N ≤ 2^|τ|`: trivially, there are only `2^|τ|` lattice positions. -/
theorem card_supracontexts_le_pow_features (τ : Finset α) (D : Database α β) :
    N τ D ≤ 2 ^ τ.card := by
  calc N τ D ≤ ((lattice τ).image (σ D)).card := by
        rw [N, supracontexts]; exact Finset.card_filter_le _ _
    _ ≤ (lattice τ).card := Finset.card_image_le
    _ = 2 ^ τ.card := by rw [lattice, Finset.card_powerset]

/-- **Guaranteed compression.**  When features outnumber exemplars
    (`|D| ≤ |τ|`), the compression factor is at least `2^(|τ|-|D|)`:
    `2^(|τ|-|D|) · N ≤ 2^|τ|`, i.e. `ρ = 2^|τ|/N ≥ 2^{|τ|-|D|}`.  In the common
    AM regime with many features and few exemplars this is exponential in the
    gap `|τ|-|D|`, with no probabilistic assumption whatsoever. -/
theorem compression (τ : Finset α) (D : Database α β) (h : D.card ≤ τ.card) :
    2 ^ (τ.card - D.card) * N τ D ≤ 2 ^ τ.card := by
  calc 2 ^ (τ.card - D.card) * N τ D
      ≤ 2 ^ (τ.card - D.card) * 2 ^ D.card := by
        gcongr; exact card_supracontexts_le_pow_D τ D
    _ = 2 ^ (τ.card - D.card + D.card) := by rw [pow_add]
    _ = 2 ^ τ.card := by rw [Nat.sub_add_cancel h]

/-! ### Worst case: adversarial datasets allow no savings -/

/-- **Adversarial worst case.**  There is a database attaining `N = 2^|τ|`, so
    `ρ = 1` and neither the distributed lattice nor the cache saves anything.

    Construction: one exemplar with the full feature set `τ`, plus, for each
    feature `f ∈ τ`, an exemplar with features `τ \ {f}` (all sharing an
    arbitrary outcome `o`).  Then `σ(m)` always contains the full exemplar (so it
    is non-empty) and, for `f ∈ τ`, the complement exemplar `⟨τ\{f}, o⟩` lies in
    `σ(m)` iff `f ∉ m`.  Hence `m ↦ σ(m)` is injective on `℘(τ)`, giving `2^|τ|`
    distinct non-empty supracontexts.  (This is the same wall as the `#P`-hardness
    of exact AM scoring: no reorganization of the lattice makes the worst case
    sub-exponential.) -/
theorem exists_no_savings (τ : Finset α) (o : β) :
    ∃ D : Database α β, N τ D = 2 ^ τ.card := by
  set D : Database α β :=
    insert (⟨τ, o⟩ : Exemplar α β) (τ.image (fun f => (⟨τ \ {f}, o⟩ : Exemplar α β)))
    with hD
  refine ⟨D, ?_⟩
  -- `σ D` is injective on the lattice ℘(τ)
  have hInj : Set.InjOn (σ D) ↑(lattice τ) := by
    intro m hm m' hm' hEq
    simp only [Finset.coe_filter, Finset.mem_coe, mem_lattice] at hm hm'
    -- recovery lemma: for x ∈ τ, ⟨τ\{x},o⟩ ∈ σ D y ↔ x ∉ y  (for y ⊆ τ)
    have hmem : ∀ x ∈ τ, ∀ y : Finset α, y ⊆ τ →
        ((⟨τ \ {x}, o⟩ : Exemplar α β) ∈ σ D y ↔ x ∉ y) := by
      intro x hx y hy
      rw [mem_σ]
      constructor
      · rintro ⟨_, hsub⟩ hxy
        have hxx : x ∈ τ \ {x} := hsub hxy
        simp at hxx
      · intro hxy
        refine ⟨by rw [hD]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx), ?_⟩
        intro z hz
        rw [Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨hy hz, fun h => hxy (h ▸ hz)⟩
    ext x
    by_cases hx : x ∈ τ
    · constructor
      · intro hxm
        by_contra hxm'
        have h1 : (⟨τ \ {x}, o⟩ : Exemplar α β) ∉ σ D m := fun hc => (hmem x hx m hm).mp hc hxm
        have h2 : (⟨τ \ {x}, o⟩ : Exemplar α β) ∈ σ D m' := (hmem x hx m' hm').mpr hxm'
        rw [hEq] at h1; exact h1 h2
      · intro hxm'
        by_contra hxm
        have h1 : (⟨τ \ {x}, o⟩ : Exemplar α β) ∉ σ D m' := fun hc => (hmem x hx m' hm').mp hc hxm'
        have h2 : (⟨τ \ {x}, o⟩ : Exemplar α β) ∈ σ D m := (hmem x hx m hm).mpr hxm
        rw [hEq] at h2; exact h1 h2
    · constructor
      · intro h; exact absurd (hm h) hx
      · intro h; exact absurd (hm' h) hx
  -- every support over the lattice is non-empty (contains the full exemplar)
  have hNonempty : ∀ E ∈ (lattice τ).image (σ D), E.Nonempty := by
    intro E hE
    rw [Finset.mem_image] at hE
    obtain ⟨m, hm, rfl⟩ := hE
    rw [mem_lattice] at hm
    exact ⟨⟨τ, o⟩, by rw [mem_σ]; exact ⟨by rw [hD]; exact Finset.mem_insert_self _ _, hm⟩⟩
  -- N = |image| = |℘(τ)| = 2^|τ|
  unfold N supracontexts
  rw [Finset.filter_true_of_mem hNonempty, Finset.card_image_of_injOn hInj,
      lattice, Finset.card_powerset]

/-! ### Model reconciliation: distributed soundness for the demo/QAM score

The Qiskit demo (`qam/`) and the classical samplers (`sampling/`) compute a
*quadratic, deterministic-homogeneity* AM score: a supracontext `m` contributes
`|σ(m)|²` to outcome `o` when `σ(m)` is non-empty and unanimously `o`.  This
differs from `totalScore` (which is linear and uses Johnsen–Johansson
δ-homogeneity), so the two are not the same function.  We reconcile the demo
model with the Lean development in two honest ways:

* `flatScore_eq_distributed` — the flat score over `℘(τ)` equals the *distributed*
  score summed over the product of two feature sub-lattices with supports
  combined by intersection.  This is the machine-checked version of the Python
  assertion `efficient_scores == classical_scores`, and it rests on `σ_union`.
* `isDetHomogeneous_imp_isHomogeneous` — deterministic homogeneity implies
  δ-homogeneity, so the demo's kept supracontexts lie inside the analogical set.
-/

/-- On disjoint blocks `s, t`, splitting `m = (m∩s) ∪ (m∩t)` recovers each block. -/
private theorem union_inter_left {s t a b : Finset α} (hst : Disjoint s t)
    (ha : a ⊆ s) (hb : b ⊆ t) : (a ∪ b) ∩ s = a := by
  rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr ha,
      Finset.disjoint_iff_inter_eq_empty.mp (hst.symm.mono_left hb), Finset.union_empty]

private theorem union_inter_right {s t a b : Finset α} (hst : Disjoint s t)
    (ha : a ⊆ s) (hb : b ⊆ t) : (a ∪ b) ∩ t = b := by
  rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hb,
      Finset.disjoint_iff_inter_eq_empty.mp (hst.mono_left ha), Finset.empty_union]

/-- **Powerset splits over disjoint blocks.**  A sum over `℘(s ∪ t)` equals the
    same sum reindexed over `℘(s) × ℘(t)` via `m ↦ (m∩s, m∩t)` (inverse
    `(a,b) ↦ a∪b`).  Pure combinatorics — this is the lattice bijection
    `℘(τ) ≅ ∏ ℘(τ_i)` at the level of sums. -/
theorem powerset_sum_split {M : Type*} [AddCommMonoid M] {s t : Finset α}
    (hst : Disjoint s t) (f : Finset α → M) :
    (s ∪ t).powerset.sum f
      = (s.powerset ×ˢ t.powerset).sum (fun p => f (p.1 ∪ p.2)) := by
  have himg : (s ∪ t).powerset
      = (s.powerset ×ˢ t.powerset).image (fun p => p.1 ∪ p.2) := by
    ext m
    simp only [Finset.mem_powerset, Finset.mem_image, Finset.mem_product]
    constructor
    · intro hm
      exact ⟨(m ∩ s, m ∩ t),
             ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩,
             by rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hm]⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact Finset.union_subset (ha.trans Finset.subset_union_left)
                                (hb.trans Finset.subset_union_right)
  have inj : ∀ p ∈ s.powerset ×ˢ t.powerset, ∀ q ∈ s.powerset ×ˢ t.powerset,
      p.1 ∪ p.2 = q.1 ∪ q.2 → p = q := by
    rintro ⟨a, b⟩ hp ⟨a', b'⟩ hq h
    simp only [Finset.mem_product, Finset.mem_powerset] at hp hq
    have e1 : a = a' := by
      have hh : (a ∪ b) ∩ s = (a' ∪ b') ∩ s := by rw [h]
      rwa [union_inter_left hst hp.1 hp.2, union_inter_left hst hq.1 hq.2] at hh
    have e2 : b = b' := by
      have hh : (a ∪ b) ∩ t = (a' ∪ b') ∩ t := by rw [h]
      rwa [union_inter_right hst hp.1 hp.2, union_inter_right hst hq.1 hq.2] at hh
    exact Prod.ext_iff.mpr ⟨e1, e2⟩
  rw [himg, Finset.sum_image inj]

/-- The score a single support set `E` contributes to outcome `o`:
    `|E|²` if `E` is non-empty and unanimously `o`, else `0` (the deterministic
    quadratic rule of the demo/QAM). -/
noncomputable def combScore (D : Database α β) (o : β) (E : Finset (Exemplar α β)) : ℕ :=
  if E.Nonempty ∧ ∀ d ∈ E, d.outcome = o then E.card ^ 2 else 0

/-- The flat AM score: `Σ_{m ⊆ τ} combScore(σ(m))`. -/
noncomputable def flatScore (τ : Finset α) (D : Database α β) (o : β) : ℕ :=
  (lattice τ).sum (fun m => combScore D o (σ D m))

/-- **Distributed soundness.**  The flat score over `℘(s ∪ t)` equals the score
    summed over the product of the two sub-lattices `℘(s) × ℘(t)`, with the
    supports combined by intersection (`σ_union`).  This is the Lean analogue of
    the Python `efficient_scores == classical_scores`: the distributed algorithm
    computes exactly the flat score. -/
theorem flatScore_eq_distributed {s t : Finset α} (hst : Disjoint s t)
    (D : Database α β) (o : β) :
    flatScore (s ∪ t) D o
      = (s.powerset ×ˢ t.powerset).sum
          (fun p => combScore D o (σ D p.1 ∩ σ D p.2)) := by
  rw [flatScore, lattice, powerset_sum_split hst]
  refine Finset.sum_congr rfl ?_
  rintro ⟨a, b⟩ _
  rw [σ_union]

/-- Deterministic homogeneity: `σ(m)` is non-empty and unanimous on its outcome. -/
def IsDetHomogeneous (D : Database α β) (m : Finset α) : Prop :=
  (σ D m).Nonempty ∧ ∃ o, ∀ d ∈ σ D m, d.outcome = o

/-- **Model bridge.**  Deterministic homogeneity implies Johnsen–Johansson
    homogeneity: the demo/QAM supracontexts are a subset of the analogical set
    `A`.  (The converse fails — a nondeterministic supracontext with `δ` constant
    but positive is δ-homogeneous yet not deterministic — which is why the two
    scores are different functions.) -/
theorem isDetHomogeneous_imp_isHomogeneous {τ : Finset α} {D : Database α β}
    {m : Finset α} (h : IsDetHomogeneous D m) : IsHomogeneous τ D m := by
  obtain ⟨hne, o, ho⟩ := h
  refine ⟨hne, fun n _hn hmn hnne => ?_⟩
  have hsub : σ D n ⊆ σ D m := σ_antitone hmn
  have hδn : δ D n = 0 := by
    rw [δ_eq_zero_iff]; intro r hr s hs; rw [ho r (hsub hr), ho s (hsub hs)]
  have hδm : δ D m = 0 := by
    rw [δ_eq_zero_iff]; intro r hr s hs; rw [ho r hr, ho s hs]
  rw [hδn, hδm]

/-! ### The k-block iterate

`flatScore_eq_distributed` splits one block off; iterating over a list of
pairwise-disjoint feature blocks gives the full distributed algorithm, which
threads the running support-intersection block by block (the Weka
`DistributedLattice`: intersect supports, one sub-lattice at a time). -/

/-- `b` is disjoint from the union of a list of blocks it is disjoint from. -/
private theorem disjoint_foldr_union {b : Finset α} :
    ∀ {L : List (Finset α)}, (∀ x ∈ L, Disjoint b x) →
      Disjoint b (L.foldr (· ∪ ·) ∅) := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons c rest ih =>
      intro h
      rw [List.foldr_cons, Finset.disjoint_union_right]
      exact ⟨h c (by simp), ih (fun x hx => h x (by simp [hx]))⟩

/-- Nested form of `powerset_sum_split`: a sum over `℘(s ∪ t)` as an outer sum
    over `℘(s)` of an inner sum over `℘(t)`. -/
theorem powerset_sum_split_nested {M : Type*} [AddCommMonoid M] {s t : Finset α}
    (hst : Disjoint s t) (f : Finset α → M) :
    (s ∪ t).powerset.sum f
      = s.powerset.sum (fun a => t.powerset.sum (fun b => f (a ∪ b))) := by
  rw [powerset_sum_split hst, Finset.sum_product]

/-- The distributed score over a list of feature blocks, threading the running
    support-intersection `acc`: for each block, sum over its sub-lattice, and
    intersect the block's support into `acc`.  Started from `acc = σ(∅) = D`,
    this is exactly the Weka distributed-lattice recombination. -/
noncomputable def distScore (D : Database α β) (o : β) :
    List (Finset α) → Finset (Exemplar α β) → ℕ
  | [], acc => combScore D o acc
  | b :: rest, acc => b.powerset.sum (fun a => distScore D o rest (acc ∩ σ D a))

/-- Key lemma: summing `combScore(σ(pre ∪ m))` over `m ⊆ ⋃blocks` equals the
    threaded `distScore` started from `σ(pre)`.  Proved by induction on the
    block list, peeling one block with `powerset_sum_split_nested` and folding
    the support with `σ_union`. -/
theorem flatScore_distScore_aux (D : Database α β) (o : β) (L : List (Finset α)) :
    L.Pairwise Disjoint → ∀ (pre : Finset α),
      (L.foldr (· ∪ ·) ∅).powerset.sum (fun m => combScore D o (σ D (pre ∪ m)))
        = distScore D o L (σ D pre) := by
  induction L with
  | nil =>
      intro _ pre
      simp only [List.foldr_nil, Finset.powerset_empty, Finset.sum_singleton,
                 Finset.union_empty, distScore]
  | cons b rest ih =>
      intro hL pre
      obtain ⟨hb, hrest⟩ := List.pairwise_cons.mp hL
      have hbrest : Disjoint b (rest.foldr (· ∪ ·) ∅) := disjoint_foldr_union hb
      simp only [List.foldr_cons, distScore]
      rw [powerset_sum_split_nested hbrest]
      refine Finset.sum_congr rfl (fun a _ha => ?_)
      rw [← σ_union, ← ih hrest (pre ∪ a)]
      exact Finset.sum_congr rfl (fun m' _hm' => by rw [← Finset.union_assoc])

/-- **k-block distributed soundness.**  For any list of pairwise-disjoint feature
    blocks, the flat score over their union equals the threaded `distScore` —
    the whole distributed algorithm (intersect supports, block by block) computes
    exactly the flat score.  The `k = 2` case is `flatScore_eq_distributed`. -/
theorem flatScore_eq_distScore {blocks : List (Finset α)}
    (hb : blocks.Pairwise Disjoint) (D : Database α β) (o : β) :
    flatScore (blocks.foldr (· ∪ ·) ∅) D o = distScore D o blocks (σ D ∅) := by
  rw [← flatScore_distScore_aux D o blocks hb ∅, flatScore, lattice]
  exact Finset.sum_congr rfl (fun m _ => by rw [Finset.empty_union])
