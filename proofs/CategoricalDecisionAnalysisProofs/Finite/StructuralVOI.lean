import DecisionAnalysisProofs.Finite.ValueOfInformation
import DecisionAnalysisProofs.Finite.Garbling

/-!
# CategoricalDecisionAnalysisProofs.Finite.StructuralVOI

**Soundness of structural zero-VOI (`observation_can_matter`, `src/structural.jl`).**

In a single-decision pipeline, `observation_can_matter(p, wire)` returns `false` when:
1. the policy already reads `wire` (duplicate observation),
2. `wire` is d-separated from all downstream utilities given the wires `W` already observed by
   the policy (so the joint likelihood of `(W, Z)` factors as `L(w, z | θ) = eW(w | θ) · g(z | w)`
   for a stochastic kernel `g` independent of `θ`), or
3. `wire` is independent of the payoff-relevant state (`L(z | θ) = q(z)`).

This module proves that in every such case, the extra observation is **Blackwell-equivalent** to
the existing information and therefore has **identically zero marginal value of information**
for every payoff table and every prior:

* **`isGarblingOf_condIndep`** and **`isGarblingOf_marginal_of_condIndep`**: if
  `eJoint θ (w, z) = eW θ w * g w z` with `StochasticKernel g`, then `eJoint` is a garbling of
  `eW` AND `eW` is a garbling of `eJoint`.
* **`valueWithInformation_condIndep_eq`** and **`evsi_condIndep_eq`**: observing `(W, Z)` has
  the exact same `valueWithInformation` and `evsi` as observing `W` alone; hence
  **`evsi_marginal_zero_of_condIndep`** (`evsi u p eJoint - evsi u p eW = 0`).
* **`evsi_duplicate_eq`**: observing an already-observed wire `W` a second time adds zero VOI.
* **`evsi_independent_eq_zero`**: an observation independent of `Θ` (`e θ z = q z`) has
  `evsi = 0` for every payoff table and nonnegative prior.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CategoricalDecisionAnalysisProofs

open DecisionAnalysisProofs Finset

variable {A Θ W Z : Type} [Fintype A] [Nonempty A] [Fintype Θ] [Fintype W] [DecidableEq W]
  [Fintype Z] {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A conditionally independent extension `eJoint θ (w, z) = eW θ w * g w z` is a garbling of
`eW`. -/
theorem isGarblingOf_condIndep (eW : Θ → W → K) {g : W → Z → K} (hg : StochasticKernel g) :
    IsGarblingOf (fun θ (p : W × Z) => eW θ p.1 * g p.1 p.2) eW := by
  refine ⟨fun w (p : W × Z) => if p.1 = w then g w p.2 else 0, ?_, ?_⟩
  · refine ⟨fun w p => ?_, fun w => ?_⟩
    · dsimp only
      split_ifs
      · exact hg.1 w p.2
      · exact le_refl 0
    · rw [Fintype.sum_prod_type]
      have h1 : ∀ w' : W, (∑ z : Z, if w' = w then g w z else 0) =
          if w' = w then ∑ z : Z, g w z else 0 := fun w' => by
        split_ifs <;> simp
      simp only [h1, hg.2 w, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · funext θ ⟨w, z⟩
    unfold garble
    have h1 : (∑ w' : W, eW θ w' * (if w = w' then g w' z else 0)) = eW θ w * g w z := by
      have : ∀ w' : W, eW θ w' * (if w = w' then g w' z else 0) =
          if w' = w then eW θ w * g w z else 0 := fun w' => by
        by_cases h : w' = w
        · subst h; simp
        · have h' : w ≠ w' := Ne.symm h
          simp [h, h']
      simp [this]
    exact h1.symm

/-- The marginal `eW` is always a garbling of the conditionally independent joint experiment
`eJoint θ (w, z) = eW θ w * g w z` (via deterministic projection onto `W`). -/
theorem isGarblingOf_marginal_of_condIndep (eW : Θ → W → K) {g : W → Z → K}
    (hg : StochasticKernel g) :
    IsGarblingOf eW (fun θ (p : W × Z) => eW θ p.1 * g p.1 p.2) := by
  refine ⟨deterministic Prod.fst, stochasticKernel_deterministic Prod.fst, ?_⟩
  funext θ w
  unfold garble deterministic
  rw [Fintype.sum_prod_type]
  have hinner : ∀ w' : W,
      (∑ z : Z, eW θ w' * g w' z * (if w = w' then (1 : K) else 0)) =
        if w' = w then eW θ w * ∑ z : Z, g w z else 0 := fun w' => by
    by_cases h : w' = w
    · subst h
      simp [← Finset.mul_sum]
    · have h' : w ≠ w' := Ne.symm h
      simp [h, h']
  rw [Finset.sum_congr rfl fun w' _ => hinner w']
  simp [hg.2 w]

/-- **Soundness of d-separation zero-VOI (`observation_can_matter = false`).** When `Z` is
conditionally independent of `Θ` given already-observed wires `W`, observing `(W, Z)` has the
exact same `valueWithInformation` as observing `W` alone, for every payoff table and prior. -/
theorem valueWithInformation_condIndep_eq (u : A → Θ → K) (p : Θ → K) (eW : Θ → W → K)
    {g : W → Z → K} (hg : StochasticKernel g) :
    valueWithInformation u p (fun θ (q : W × Z) => eW θ q.1 * g q.1 q.2) =
      valueWithInformation u p eW :=
  le_antisymm ((isGarblingOf_condIndep eW hg).valueWithInformation_le u p)
    ((isGarblingOf_marginal_of_condIndep eW hg).valueWithInformation_le u p)

/-- **EVSI invariance under conditionally independent observations.** -/
theorem evsi_condIndep_eq (u : A → Θ → K) (p : Θ → K) (eW : Θ → W → K)
    {g : W → Z → K} (hg : StochasticKernel g) :
    evsi u p (fun θ (q : W × Z) => eW θ q.1 * g q.1 q.2) = evsi u p eW := by
  unfold evsi
  rw [valueWithInformation_condIndep_eq u p eW hg]

/-- The marginal value of observing a conditionally independent wire `Z` on top of `W` is
identically zero. -/
theorem evsi_marginal_zero_of_condIndep (u : A → Θ → K) (p : Θ → K) (eW : Θ → W → K)
    {g : W → Z → K} (hg : StochasticKernel g) :
    evsi u p (fun θ (q : W × Z) => eW θ q.1 * g q.1 q.2) - evsi u p eW = 0 := by
  rw [evsi_condIndep_eq u p eW hg, sub_self]

/-- **Already-observed wire (`w ∈ policy.ins`).** Observing a copy `(W, W)` of an already
observed wire yields the exact same EVSI as observing `W` once. -/
theorem evsi_duplicate_eq (u : A → Θ → K) (p : Θ → K) (eW : Θ → W → K) :
    evsi u p (fun θ (q : W × W) => eW θ q.1 * deterministic id q.1 q.2) = evsi u p eW :=
  evsi_condIndep_eq u p eW (stochasticKernel_deterministic id)

/-- **Independent wire.** An experiment whose likelihood `e θ z = q z` does not depend on the
state `θ` has EVSI identically zero for every payoff table and prior. -/
theorem evsi_independent_eq_zero (u : A → Θ → K) (p : Θ → K) {q : Z → K}
    (hq0 : ∀ z, 0 ≤ q z) (hq1 : ∑ z, q z = 1) :
    evsi u p (fun _ z => q z) = 0 := by
  have hgarb : IsGarblingOf (fun (_ : Θ) z => q z) (constantExperiment (Θ := Θ) (K := K)) := by
    refine ⟨fun _ z => q z, ⟨fun _ z => hq0 z, fun _ => hq1⟩, ?_⟩
    funext θ z
    simp [garble, constantExperiment]
  have hle : evsi u p (fun _ z => q z) ≤ 0 := by
    have h := hgarb.evsi_le u p
    rw [evsi_constant] at h
    exact h
  exact le_antisymm hle (evsi_nonneg u p (fun _ => hq1))

end CategoricalDecisionAnalysisProofs
