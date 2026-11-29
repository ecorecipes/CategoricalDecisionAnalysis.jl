import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# CategoricalDecisionAnalysisProofs.Finite.ParetoComposition

**S3: multi-objective Pareto-front composition** (after Watanabe et al. and Censi's co-design).
Backs `src/pareto_compose.jl` (`pareto_frontier`, `pareto_sum`, `pareto_pullback`,
`open_pareto_front`, `pareto_compose`).

Scalar optimisation fails to compose in open decision diagrams, because an action suboptimal for
a local component can still be optimal globally. At the level of **Pareto fronts** over additive
objectives and nonnegative stochastic transitions, however, pruning dominated vectors **commutes**
with composition:

* **`vecDom_irrefl`**, **`vecDom_trans`**, **`vecDom_asymm`**: strict Pareto dominance is a
  strict partial order on `Fin k → K`.
* **`exists_mem_paretoFilter_ge`**: external stability on finite sets — every `x ∈ S` is either
  in `paretoFilter S` or strictly dominated by some `y ∈ paretoFilter S`.
* **`paretoFilter_nonempty`**, **`paretoFilter_idempotent`**: the Pareto front of a nonempty
  finite set is nonempty and idempotent.
* **S3 (`paretoFilter_minkowskiSum_eq`)**: pruning before Minkowski addition yields the **exact
  same** Pareto front as pruning after:
  `paretoFilter (minkowskiSum (paretoFilter A) (paretoFilter B)) = paretoFilter (minkowskiSum A B)`.
* **`paretoFilter_scale_eq`**: positive scaling commutes with `paretoFilter`.
* **`paretoFilter_weightedMinkowski_eq`**: stochastic kernel pullback (nonnegative linear
  combinations of per-outcome Pareto fronts) commutes with `paretoFilter`.
* **`scalarisation_mem_paretoFilter`**: every maximiser of a strictly positive linear
  scalarisation lies on the Pareto front.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CategoricalDecisionAnalysisProofs

open Finset

variable {k : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Strict Pareto dominance: `u` dominates `v` when `u` is at least as good in every objective
and strictly better in at least one. -/
def VecDom (u v : Fin k → K) : Prop :=
  (∀ i, v i ≤ u i) ∧ ∃ i, v i < u i

instance (u v : Fin k → K) : Decidable (VecDom u v) := by
  unfold VecDom; infer_instance

theorem vecDom_irrefl (u : Fin k → K) : ¬ VecDom u u := by
  rintro ⟨-, i, hi⟩
  exact lt_irrefl _ hi

theorem vecDom_trans {u v w : Fin k → K} (huv : VecDom u v) (hvw : VecDom v w) : VecDom u w := by
  refine ⟨fun i => (hvw.1 i).trans (huv.1 i), ?_⟩
  obtain ⟨i, hi⟩ := hvw.2
  exact ⟨i, lt_of_lt_of_le hi (huv.1 i)⟩

theorem vecDom_asymm {u v : Fin k → K} (h : VecDom u v) : ¬ VecDom v u :=
  fun h' => vecDom_irrefl u (vecDom_trans h h')

/-- Componentwise weak dominance (`v ≤ u` in every coordinate). -/
def VecLe (v u : Fin k → K) : Prop := ∀ i, v i ≤ u i

theorem vecLe_refl (u : Fin k → K) : VecLe u u := fun _ => le_refl _

theorem vecDom_of_vecDom_vecLe {u v w : Fin k → K} (h1 : VecDom u v) (h2 : VecLe w v) :
    VecDom u w := by
  refine ⟨fun i => (h2 i).trans (h1.1 i), ?_⟩
  obtain ⟨i, hi⟩ := h1.2
  exact ⟨i, lt_of_le_of_lt (h2 i) hi⟩

theorem vecDom_add_left {u₁ u₂ v₁ v₂ : Fin k → K} (h1 : VecDom u₁ v₁) (h2 : VecLe v₂ u₂) :
    VecDom (fun i => u₁ i + u₂ i) (fun i => v₁ i + v₂ i) := by
  refine ⟨fun i => add_le_add (h1.1 i) (h2 i), ?_⟩
  obtain ⟨i, hi⟩ := h1.2
  exact ⟨i, add_lt_add_of_lt_of_le hi (h2 i)⟩

theorem vecDom_add_right {u₁ u₂ v₁ v₂ : Fin k → K} (h1 : VecLe v₁ u₁) (h2 : VecDom u₂ v₂) :
    VecDom (fun i => u₁ i + u₂ i) (fun i => v₁ i + v₂ i) := by
  refine ⟨fun i => add_le_add (h1 i) (h2.1 i), ?_⟩
  obtain ⟨i, hi⟩ := h2.2
  exact ⟨i, add_lt_add_of_le_of_lt (h1 i) hi⟩

theorem vecDom_smul {c : K} (hc : 0 < c) {u v : Fin k → K} (h : VecDom u v) :
    VecDom (fun i => c * u i) (fun i => c * v i) := by
  refine ⟨fun i => mul_le_mul_of_nonneg_left (h.1 i) (le_of_lt hc), ?_⟩
  obtain ⟨i, hi⟩ := h.2
  exact ⟨i, mul_lt_mul_of_pos_left hi hc⟩

/-- The Pareto front of a finite set of payoff vectors. -/
def paretoFilter (S : Finset (Fin k → K)) : Finset (Fin k → K) :=
  S.filter fun x => ∀ y ∈ S, ¬ VecDom y x

theorem paretoFilter_subset (S : Finset (Fin k → K)) : paretoFilter S ⊆ S :=
  Finset.filter_subset _ S

theorem mem_paretoFilter_iff {S : Finset (Fin k → K)} {x : Fin k → K} :
    x ∈ paretoFilter S ↔ x ∈ S ∧ ∀ y ∈ S, ¬ VecDom y x :=
  Finset.mem_filter

/-- **External stability on finite sets:** every point of `S` is either on the Pareto front
or strictly dominated by a point on the Pareto front. -/
theorem exists_mem_paretoFilter_ge (S : Finset (Fin k → K)) :
    ∀ x ∈ S, x ∈ paretoFilter S ∨ ∃ y ∈ paretoFilter S, VecDom y x := by
  -- Induction on the number of strict dominators in `S`.
  have haux : ∀ n : ℕ, ∀ x ∈ S, (S.filter fun y => VecDom y x).card ≤ n →
      x ∈ paretoFilter S ∨ ∃ y ∈ paretoFilter S, VecDom y x := by
    intro n
    induction n with
    | zero =>
      intro x hx hcard
      left
      rw [mem_paretoFilter_iff]
      refine ⟨hx, fun y hy hdom => ?_⟩
      have hmem : y ∈ S.filter fun z => VecDom z x := Finset.mem_filter.mpr ⟨hy, hdom⟩
      have hpos : 0 < (S.filter fun z => VecDom z x).card := Finset.card_pos.mpr ⟨y, hmem⟩
      omega
    | succ n ih =>
      intro x hx hcard
      by_cases hdom : ∃ y ∈ S, VecDom y x
      · obtain ⟨y, hy, hyx⟩ := hdom
        have hsub : (S.filter fun z => VecDom z y) ⊂ (S.filter fun z => VecDom z x) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨y, Finset.mem_filter.mpr ⟨hy, hyx⟩, fun h =>
              vecDom_irrefl y (Finset.mem_filter.mp h).2⟩
          · intro z hz
            obtain ⟨hzS, hzy⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨hzS, vecDom_trans hzy hyx⟩
        have hlt : (S.filter fun z => VecDom z y).card < (S.filter fun z => VecDom z x).card :=
          Finset.card_lt_card hsub
        have hy_le : (S.filter fun z => VecDom z y).card ≤ n := by omega
        rcases ih y hy hy_le with hyP | ⟨w, hwP, hwy⟩
        · exact Or.inr ⟨y, hyP, hyx⟩
        · exact Or.inr ⟨w, hwP, vecDom_trans hwy hyx⟩
      · push Not at hdom
        exact Or.inl (mem_paretoFilter_iff.mpr ⟨hx, hdom⟩)
  intro x hx
  exact haux (S.filter fun y => VecDom y x).card x hx (le_refl _)

/-- Every nonempty finite set has a nonempty Pareto front. -/
theorem paretoFilter_nonempty {S : Finset (Fin k → K)} (hS : S.Nonempty) :
    (paretoFilter S).Nonempty := by
  obtain ⟨x, hx⟩ := hS
  rcases exists_mem_paretoFilter_ge S x hx with hxP | ⟨y, hyP, -⟩
  · exact ⟨x, hxP⟩
  · exact ⟨y, hyP⟩

/-- `paretoFilter` is idempotent. -/
theorem paretoFilter_idempotent (S : Finset (Fin k → K)) :
    paretoFilter (paretoFilter S) = paretoFilter S := by
  ext x
  simp only [mem_paretoFilter_iff]
  constructor
  · exact fun h => h.1
  · intro ⟨hxS, hxdom⟩
    exact ⟨⟨hxS, hxdom⟩, fun y hy => hxdom y hy.1⟩

/-- Minkowski sum of two finite sets of payoff vectors (sequential or parallel additive
combination of multi-objective components). -/
def minkowskiSum (A B : Finset (Fin k → K)) : Finset (Fin k → K) :=
  (A ×ˢ B).image fun p => fun i => p.1 i + p.2 i

theorem mem_minkowskiSum_iff {A B : Finset (Fin k → K)} {z : Fin k → K} :
    z ∈ minkowskiSum A B ↔ ∃ a ∈ A, ∃ b ∈ B, (fun i => a i + b i) = z := by
  unfold minkowskiSum
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

/-- **S3 (Pareto-front composition theorem).** Pruning dominated options locally inside each
component before Minkowski addition yields the **exact same** global Pareto front as
enumerating all composite options and pruning globally. -/
theorem paretoFilter_minkowskiSum_eq (A B : Finset (Fin k → K)) :
    paretoFilter (minkowskiSum (paretoFilter A) (paretoFilter B)) =
      paretoFilter (minkowskiSum A B) := by
  have hsub : minkowskiSum (paretoFilter A) (paretoFilter B) ⊆ minkowskiSum A B := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_minkowskiSum_iff.mp hz
    exact mem_minkowskiSum_iff.mpr ⟨a, (paretoFilter_subset A) ha, b, (paretoFilter_subset B) hb, rfl⟩
  ext z
  simp only [mem_paretoFilter_iff]
  constructor
  · rintro ⟨hzP, hnd⟩
    refine ⟨hsub hzP, fun w hw hdom => ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_minkowskiSum_iff.mp hw
    -- Replace `a` and `b` by Pareto-undominated vectors dominating (or equal to) them.
    have ha' : ∃ a' ∈ paretoFilter A, VecLe a a' := by
      rcases exists_mem_paretoFilter_ge A a ha with h | ⟨a', ha', hda⟩
      · exact ⟨a, h, vecLe_refl a⟩
      · exact ⟨a', ha', hda.1⟩
    have hb' : ∃ b' ∈ paretoFilter B, VecLe b b' := by
      rcases exists_mem_paretoFilter_ge B b hb with h | ⟨b', hb', hdb⟩
      · exact ⟨b, h, vecLe_refl b⟩
      · exact ⟨b', hb', hdb.1⟩
    obtain ⟨a', ha'P, ha_le⟩ := ha'
    obtain ⟨b', hb'P, hb_le⟩ := hb'
    have hw'_mem : (fun i => a' i + b' i) ∈ minkowskiSum (paretoFilter A) (paretoFilter B) :=
      mem_minkowskiSum_iff.mpr ⟨a', ha'P, b', hb'P, rfl⟩
    have hw'_dom : VecDom (fun i => a' i + b' i) z := by
      have hle : VecLe (fun i => a i + b i) (fun i => a' i + b' i) := fun i =>
        add_le_add (ha_le i) (hb_le i)
      refine ⟨fun i => (hdom.1 i).trans (hle i), ?_⟩
      obtain ⟨i, hi⟩ := hdom.2
      exact ⟨i, lt_of_lt_of_le hi (hle i)⟩
    exact hnd _ hw'_mem hw'_dom
  · rintro ⟨hzAB, hnd⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_minkowskiSum_iff.mp hzAB
    have haP : a ∈ paretoFilter A := by
      rw [mem_paretoFilter_iff]
      refine ⟨ha, fun a' ha' hda => ?_⟩
      have hmem : (fun i => a' i + b i) ∈ minkowskiSum A B :=
        mem_minkowskiSum_iff.mpr ⟨a', ha', b, hb, rfl⟩
      exact hnd _ hmem (vecDom_add_left hda (vecLe_refl b))
    have hbP : b ∈ paretoFilter B := by
      rw [mem_paretoFilter_iff]
      refine ⟨hb, fun b' hb' hdb => ?_⟩
      have hmem : (fun i => a i + b' i) ∈ minkowskiSum A B :=
        mem_minkowskiSum_iff.mpr ⟨a, ha, b', hb', rfl⟩
      exact hnd _ hmem (vecDom_add_right (vecLe_refl a) hdb)
    refine ⟨mem_minkowskiSum_iff.mpr ⟨a, haP, b, hbP, rfl⟩, fun w hw => hnd w (hsub hw)⟩

/-- Scaling every vector in a finite set by a constant `c`. -/
def scaleSet (c : K) (A : Finset (Fin k → K)) : Finset (Fin k → K) :=
  A.image fun a => fun i => c * a i

/-- Positive scaling commutes with `paretoFilter`. -/
theorem paretoFilter_scale_eq {c : K} (hc : 0 < c) (A : Finset (Fin k → K)) :
    paretoFilter (scaleSet c A) = scaleSet c (paretoFilter A) := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  ext z
  simp only [mem_paretoFilter_iff, scaleSet, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hnd⟩
    refine ⟨a, ⟨ha, fun a' ha' hdom => ?_⟩, rfl⟩
    exact hnd (fun i => c * a' i) ⟨a', ha', rfl⟩ (vecDom_smul hc hdom)
  · rintro ⟨a, ⟨ha, hnd⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    rintro _ ⟨a', ha', rfl⟩ hdom
    have hdom' : VecDom a' a := by
      refine ⟨fun i => ?_, ?_⟩
      · have hi := hdom.1 i
        exact le_of_mul_le_mul_left hi hc
      · obtain ⟨i, hi⟩ := hdom.2
        exact ⟨i, lt_of_mul_lt_mul_left hi (le_of_lt hc)⟩
    exact hnd a' ha' hdom'

/-- Nonnegative-weighted Minkowski sum of a list of `(weight, payoff-set)` branches, modelling
exact pullback of per-outcome Pareto fronts through a finite stochastic kernel. -/
def weightedMinkowski : List (K × Finset (Fin k → K)) → Finset (Fin k → K)
  | [] => {fun _ => 0}
  | (w, A) :: rest => minkowskiSum (scaleSet w A) (weightedMinkowski rest)

/-- Zero scaling collapses any nonempty set to `{0}`, which is unchanged by `paretoFilter`. -/
theorem scaleSet_zero {A : Finset (Fin k → K)} (hA : A.Nonempty) :
    scaleSet (0 : K) A = {fun _ => 0} := by
  ext z
  simp only [scaleSet, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨a, -, rfl⟩
    funext i; simp
  · rintro rfl
    obtain ⟨a, ha⟩ := hA
    exact ⟨a, ha, by funext i; simp⟩

/-- **Stochastic kernel pullback commutes with `paretoFilter`.** Given nonnegative transition
probabilities `w ≥ 0` and nonempty per-outcome payoff sets `A`, pruning each branch to its
Pareto front before computing the weighted Minkowski expectation produces the **exact same**
Pareto front as enumerating all outcome-contingent policies and pruning globally. -/
theorem paretoFilter_weightedMinkowski_eq (ls : List (K × Finset (Fin k → K)))
    (hw : ∀ p ∈ ls, 0 ≤ p.1 ∧ p.2.Nonempty) :
    paretoFilter (weightedMinkowski (ls.map fun p => (p.1, paretoFilter p.2))) =
      paretoFilter (weightedMinkowski ls) := by
  induction ls with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨w, A⟩
    have hhd := hw (w, A) (by simp)
    have htl : ∀ p ∈ tl, 0 ≤ p.1 ∧ p.2.Nonempty := fun p hp => hw p (by simp [hp])
    simp only [List.map_cons, weightedMinkowski]
    rw [← paretoFilter_minkowskiSum_eq (scaleSet w (paretoFilter A))
          (weightedMinkowski (tl.map fun p => (p.1, paretoFilter p.2))),
        ih htl]
    have hscale : paretoFilter (scaleSet w (paretoFilter A)) = paretoFilter (scaleSet w A) := by
      rcases lt_or_eq_of_le hhd.1 with hpos | hzero
      · rw [paretoFilter_scale_eq hpos (paretoFilter A), paretoFilter_idempotent,
            ← paretoFilter_scale_eq hpos A]
      · subst hzero
        rw [scaleSet_zero (paretoFilter_nonempty hhd.2), scaleSet_zero hhd.2]
    rw [hscale, paretoFilter_minkowskiSum_eq]

/-- Every maximiser of a strictly positive linear scalarisation lies on the Pareto front. -/
theorem scalarisation_mem_paretoFilter {S : Finset (Fin k → K)} {w : Fin k → K}
    (hw : ∀ i, 0 < w i) {x : Fin k → K} (hx : x ∈ S)
    (hmax : ∀ y ∈ S, ∑ i, w i * y i ≤ ∑ i, w i * x i) : x ∈ paretoFilter S := by
  rw [mem_paretoFilter_iff]
  refine ⟨hx, fun y hy hdom => ?_⟩
  obtain ⟨j, hj⟩ := hdom.2
  have hlt : ∑ i, w i * x i < ∑ i, w i * y i :=
    Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hdom.1 i) (le_of_lt (hw i)))
      ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left hj (hw j)⟩
  linarith [hmax y hy]

end CategoricalDecisionAnalysisProofs
