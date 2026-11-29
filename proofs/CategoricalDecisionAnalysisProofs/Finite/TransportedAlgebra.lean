import CategoricalDecisionAnalysisProofs.Finite.Pullback
import CategoricalDecisionAnalysisProofs.Finite.Sequential
import DecisionAnalysisProofs.Finite.CertaintyEquivalentVOI

/-!
# CategoricalDecisionAnalysisProofs.Finite.TransportedAlgebra

**C4 (certainty-equivalent clause):** transporting an `UncertaintyAlgebra` along a bijection
`u : R ≃ S` yields a genuine Eilenberg-Moore algebra `transportedAlgebra E u` (`TransportedAlgebra`
in `src/monads.jl`), and under constant absolute risk aversion (CARA, `ExponentialUtility`)
the transported certainty equivalent satisfies **both** monotonicity and stage-reward additivity,
hence admits **exact flat backward induction**!

## Results

* **`transportedAlgebra`**: generic algebra transport along `u : R ≃ S`, satisfying `expect_pure`
  and `expect_bind` (exact Eilenberg-Moore laws).
* **`transportedAlgebra_monotoneAt`**: when `u` and `u.symm` are monotone, monotonicity transfers.
* **`transportedAlgebra_pullback`**: value pullback along `transportedAlgebra E u` conjugates
  the base pullback: `pullback (transportedAlgebra E u) f g = u.symm ∘ pullback E f (u ∘ g)`.
* **`caraCE_pure`** and **`caraCE_bind`**: for CARA risk aversion `r > 0`, the certainty
  equivalent `caraCE r p g = -(Real.log (∑ x, p x * Real.exp (-r * g x))) / r` satisfies the
  exact unit and multiplication (associativity / reduction of compound lotteries) laws on
  normalised probability distributions!
* **`cara_twoStage_flat_eq_nested`** and **`cara_twoStage_backward_optimal`**: in a two-stage
  stochastic decision problem with additive stage rewards, CARA certainty-equivalent utility
  satisfies flat = nested (`TwoStage.flatValue_eq_nestedValue` analogue) so backward induction
  is **strictly optimal for the flat total-reward CARA certainty equivalent**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CategoricalDecisionAnalysisProofs

open DecisionAnalysisProofs Finset

/-! ### Generic transported algebra (C4) -/

/-- Transport an `UncertaintyAlgebra T S` along any bijection `u : R ≃ S` to obtain an
`UncertaintyAlgebra T R` whose aggregate is the certainty equivalent `u⁻¹(E[u(f)])`. -/
def transportedAlgebra {T : Type → Type} {R S : Type} (E : UncertaintyAlgebra T S) (u : R ≃ S) :
    UncertaintyAlgebra T R where
  pure := E.pure
  bind := E.bind
  expect f m := u.symm (E.expect (fun x => u (f x)) m)
  expect_pure f x := by
    rw [E.expect_pure, Equiv.symm_apply_apply]
  expect_bind f m k := by
    rw [E.expect_bind]
    refine congrArg u.symm (congrArg (fun g => E.expect g m) (funext fun x => ?_))
    rw [Equiv.apply_symm_apply]

theorem transportedAlgebra_pullback {T : Type → Type} {R S X Y : Type} [Fintype X]
    [DecidableEq X] [Fintype Y] [DecidableEq Y] (E : UncertaintyAlgebra T S) (u : R ≃ S)
    (f : X → T Y) (g : Y → R) (x : X) :
    (transportedAlgebra E u).pullback f g x = u.symm (E.pullback f (fun y => u (g y)) x) :=
  rfl

theorem transportedAlgebra_monotoneAt {T : Type → Type} {R S X : Type} [Fintype X]
    [DecidableEq X] [Preorder R] [Preorder S] (E : UncertaintyAlgebra T S) (u : R ≃ S)
    (hu : Monotone u) (hinv : Monotone u.symm) {m : T X} (hm : E.MonotoneAt m) :
    (transportedAlgebra E u).MonotoneAt m := fun f g hfg =>
  hinv (hm (fun x => u (f x)) (fun x => u (g x)) fun x => hu (hfg x))

theorem transportedAlgebra_additiveAt_of_hom {T : Type → Type} {R S X : Type} [Fintype X]
    [DecidableEq X] [Add R] [Mul S] (E : UncertaintyAlgebra T S) (u : R ≃ S) {m : T X}
    (hscale : ∀ (s : S) (g : X → S), E.expect (fun x => s * g x) m = s * E.expect g m)
    (α : R → S) (hadd : ∀ c r, u (c + r) = α c * u r)
    (hinv : ∀ c s, u.symm (α c * s) = c + u.symm s) :
    (transportedAlgebra E u).AdditiveAt m := by
  intro c f
  show u.symm (E.expect (fun x => u (c + f x)) m) = c + u.symm (E.expect (fun x => u (f x)) m)
  have heq : (fun x => u (c + f x)) = fun x => α c * u (f x) := funext fun x => hadd c (f x)
  rw [heq, hscale, hinv]

/-! ### Concrete CARA certainty-equivalent algebra over `ℝ` -/

section CARA

variable {X Y A₁ X₁ A₂ X₂ : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype A₁] [Nonempty A₁] [Fintype X₁] [Nonempty X₁] [DecidableEq X₁]
  [Fintype A₂] [Nonempty A₂] [Fintype X₂] [Nonempty X₂] [DecidableEq X₂]

/-- **C4 (CARA unit law).** The CARA certainty equivalent of a point mass at `x` is `f x`. -/
theorem caraCE_pure {r : ℝ} (hr : 0 < r) (f : X → ℝ) (x : X) :
    caraCE r (fun y => if y = x then (1 : ℝ) else 0) f = f x := by
  have hr_ne : r ≠ 0 := ne_of_gt hr
  unfold caraCE
  have hsum : (∑ y : X, (if y = x then (1 : ℝ) else 0) * Real.exp (-r * f y)) =
      Real.exp (-r * f x) := by
    simp
  rw [hsum, Real.log_exp]
  field_simp [hr_ne]

/-- **C4 (CARA Eilenberg-Moore multiplication / reduction of compound lotteries).**
Evaluating `caraCE` on a two-step stochastic transition `garble m k` equals applying `caraCE`
stage by stage. -/
theorem caraCE_bind {r : ℝ} (hr : 0 < r) (m : X → ℝ)
    {k : X → Y → ℝ} (hk : StochasticKernel k) (f : Y → ℝ) :
    caraCE r (fun y => ∑ x, m x * k x y) f =
      caraCE r m (fun x => caraCE r (k x) f) := by
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hinner : ∀ x : X, Real.exp (-r * caraCE r (k x) f) = ∑ y, k x y * Real.exp (-r * f y) := by
    intro x
    have hpos : 0 < ∑ y, k x y * Real.exp (-r * f y) := by
      have hex : ∃ y, 0 < k x y := by
        by_contra hall
        push Not at hall
        have hzero : ∑ y, k x y = 0 :=
          Finset.sum_eq_zero fun y _ => le_antisymm (hall y) (hk.1 x y)
        linarith [hk.2 x]
      obtain ⟨y₀, hy₀⟩ := hex
      exact Finset.sum_pos' (fun y _ => mul_nonneg (hk.1 x y) (le_of_lt (Real.exp_pos _)))
        ⟨y₀, Finset.mem_univ y₀, mul_pos hy₀ (Real.exp_pos _)⟩
    unfold caraCE
    have hmul : -r * (-(1 / r) * Real.log (∑ y, k x y * Real.exp (-r * f y))) =
        Real.log (∑ y, k x y * Real.exp (-r * f y)) := by
      field_simp [hr_ne]
    rw [hmul, Real.exp_log hpos]
  have hsum : (∑ y, (∑ x, m x * k x y) * Real.exp (-r * f y)) =
      ∑ x, m x * Real.exp (-r * caraCE r (k x) f) := by
    calc ∑ y, (∑ x, m x * k x y) * Real.exp (-r * f y)
        = ∑ y, ∑ x, m x * (k x y * Real.exp (-r * f y)) :=
            Finset.sum_congr rfl fun y _ => by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x, ∑ y, m x * (k x y * Real.exp (-r * f y)) := Finset.sum_comm
      _ = ∑ x, m x * ∑ y, k x y * Real.exp (-r * f y) :=
            Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm
      _ = ∑ x, m x * Real.exp (-r * caraCE r (k x) f) :=
            Finset.sum_congr rfl fun x _ => by rw [hinner x]
  show -(1 / r) * Real.log (∑ y, (∑ x, m x * k x y) * Real.exp (-r * f y)) =
    -(1 / r) * Real.log (∑ x, m x * Real.exp (-r * caraCE r (k x) f))
  rw [hsum]

/-- **CARA flat vs. nested two-stage equivalence.** Under CARA utility (`r > 0`), the flat
certainty equivalent of total two-stage reward `r₁ + r₂` equals the nested certainty equivalent
computed stage by stage, so CARA admits exact flat backward induction! -/
theorem cara_twoStage_flat_eq_nested {r : ℝ} (hr : 0 < r)
    (step₁ : A₁ → X₁ → ℝ)
    (reward₁ : A₁ → X₁ → ℝ) (step₂ : X₁ → A₂ → X₂ → ℝ)
    (h₂ : ∀ x₁ a₂, NonnegPrior (step₂ x₁ a₂) ∧ NormalisedPrior (step₂ x₁ a₂))
    (reward₂ : X₁ → A₂ → X₂ → ℝ) (a₁ : A₁) (π : X₁ → A₂) :
    caraCE r (fun t : X₁ × X₂ => step₁ a₁ t.1 * step₂ t.1 (π t.1) t.2)
      (fun t => reward₁ a₁ t.1 + reward₂ t.1 (π t.1) t.2) =
    caraCE r (step₁ a₁)
      (fun x₁ => reward₁ a₁ x₁ + caraCE r (step₂ x₁ (π x₁)) (reward₂ x₁ (π x₁))) := by
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hinner : ∀ x₁,
      Real.exp (-r * (reward₁ a₁ x₁ + caraCE r (step₂ x₁ (π x₁)) (reward₂ x₁ (π x₁)))) =
        ∑ x₂, step₂ x₁ (π x₁) x₂ * Real.exp (-r * (reward₁ a₁ x₁ + reward₂ x₁ (π x₁) x₂)) := by
    intro x₁
    have hadd : reward₁ a₁ x₁ + caraCE r (step₂ x₁ (π x₁)) (reward₂ x₁ (π x₁)) =
        caraCE r (step₂ x₁ (π x₁)) (fun x₂ => reward₁ a₁ x₁ + reward₂ x₁ (π x₁) x₂) := by
      have hcomm : (fun x₂ => reward₁ a₁ x₁ + reward₂ x₁ (π x₁) x₂) =
          fun x₂ => reward₂ x₁ (π x₁) x₂ + reward₁ a₁ x₁ :=
        funext fun x₂ => add_comm _ _
      rw [hcomm, caraCE_add_const hr_ne (h₂ x₁ (π x₁)).1 (h₂ x₁ (π x₁)).2
        (reward₂ x₁ (π x₁)) (reward₁ a₁ x₁), add_comm]
    rw [hadd]
    have hpos : 0 < ∑ x₂, step₂ x₁ (π x₁) x₂ *
        Real.exp (-r * (reward₁ a₁ x₁ + reward₂ x₁ (π x₁) x₂)) := by
      have hex : ∃ x₂, 0 < step₂ x₁ (π x₁) x₂ := by
        by_contra hall
        push Not at hall
        have hz : ∑ x₂, step₂ x₁ (π x₁) x₂ = 0 :=
          Finset.sum_eq_zero fun x₂ _ => le_antisymm (hall x₂) ((h₂ x₁ (π x₁)).1 x₂)
        have hnorm : ∑ x₂, step₂ x₁ (π x₁) x₂ = 1 := (h₂ x₁ (π x₁)).2
        linarith
      obtain ⟨x₂, hx₂⟩ := hex
      exact Finset.sum_pos'
        (fun y _ => mul_nonneg ((h₂ x₁ (π x₁)).1 y) (le_of_lt (Real.exp_pos _)))
        ⟨x₂, Finset.mem_univ x₂, mul_pos hx₂ (Real.exp_pos _)⟩
    unfold caraCE
    have hmul : -r * (-(1 / r) * Real.log (∑ x₂, step₂ x₁ (π x₁) x₂ *
          Real.exp (-r * (reward₁ a₁ x₁ + reward₂ x₁ (π x₁) x₂)))) =
        Real.log (∑ x₂, step₂ x₁ (π x₁) x₂ *
          Real.exp (-r * (reward₁ a₁ x₁ + reward₂ x₁ (π x₁) x₂))) := by
      field_simp [hr_ne]
    rw [hmul, Real.exp_log hpos]
  have hsum : (∑ t : X₁ × X₂, (step₁ a₁ t.1 * step₂ t.1 (π t.1) t.2) *
        Real.exp (-r * (reward₁ a₁ t.1 + reward₂ t.1 (π t.1) t.2))) =
      ∑ x₁ : X₁, step₁ a₁ x₁ *
        Real.exp (-r * (reward₁ a₁ x₁ + caraCE r (step₂ x₁ (π x₁)) (reward₂ x₁ (π x₁)))) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [hinner x₁, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x₂ _ => by ring
  show -(1 / r) * Real.log (∑ t : X₁ × X₂, (step₁ a₁ t.1 * step₂ t.1 (π t.1) t.2) *
        Real.exp (-r * (reward₁ a₁ t.1 + reward₂ t.1 (π t.1) t.2))) =
    -(1 / r) * Real.log (∑ x₁ : X₁, step₁ a₁ x₁ *
        Real.exp (-r * (reward₁ a₁ x₁ + caraCE r (step₂ x₁ (π x₁)) (reward₂ x₁ (π x₁)))))
  rw [hsum]

/-- **C4 + C7b (CARA backward induction is flat-optimal).** Under CARA risk aversion `r > 0`,
choosing a stage-2 policy `π` that maximises `caraCE` at every `x₁` and a stage-1 action `a₁`
that maximises stage-1 `caraCE` of `reward₁ + stage2_opt` attains the global maximum of the
**flat** total-reward CARA certainty equivalent over all two-stage policies. -/
theorem cara_twoStage_backward_optimal {r : ℝ} (hr : 0 < r)
    (step₁ : A₁ → X₁ → ℝ) (h₁ : ∀ a₁, NonnegPrior (step₁ a₁) ∧ NormalisedPrior (step₁ a₁))
    (reward₁ : A₁ → X₁ → ℝ) (step₂ : X₁ → A₂ → X₂ → ℝ)
    (h₂ : ∀ x₁ a₂, NonnegPrior (step₂ x₁ a₂) ∧ NormalisedPrior (step₂ x₁ a₂))
    (reward₂ : X₁ → A₂ → X₂ → ℝ)
    {a₁ : A₁} {π : X₁ → A₂}
    (hπ : ∀ x₁ a₂, caraCE r (step₂ x₁ a₂) (reward₂ x₁ a₂) ≤
      caraCE r (step₂ x₁ (π x₁)) (reward₂ x₁ (π x₁)))
    (ha₁ : ∀ a₁', caraCE r (step₁ a₁')
        (fun x₁ => reward₁ a₁' x₁ + caraCE r (step₂ x₁ (π x₁)) (reward₂ x₁ (π x₁))) ≤
      caraCE r (step₁ a₁)
        (fun x₁ => reward₁ a₁ x₁ + caraCE r (step₂ x₁ (π x₁)) (reward₂ x₁ (π x₁))))
    (a₁' : A₁) (π' : X₁ → A₂) :
    caraCE r (fun t : X₁ × X₂ => step₁ a₁' t.1 * step₂ t.1 (π' t.1) t.2)
      (fun t => reward₁ a₁' t.1 + reward₂ t.1 (π' t.1) t.2) ≤
    caraCE r (fun t : X₁ × X₂ => step₁ a₁ t.1 * step₂ t.1 (π t.1) t.2)
      (fun t => reward₁ a₁ t.1 + reward₂ t.1 (π t.1) t.2) := by
  rw [cara_twoStage_flat_eq_nested hr step₁ reward₁ step₂ h₂ reward₂ a₁' π',
      cara_twoStage_flat_eq_nested hr step₁ reward₁ step₂ h₂ reward₂ a₁ π]
  have hmono := caraCE_mono hr (h₁ a₁').1 (h₁ a₁').2
    (fun x₁ => add_le_add (le_refl (reward₁ a₁' x₁)) (hπ x₁ (π' x₁)))
  exact hmono.trans (ha₁ a₁')

end CARA

end CategoricalDecisionAnalysisProofs
