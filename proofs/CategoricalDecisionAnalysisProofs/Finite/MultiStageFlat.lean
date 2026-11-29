import CategoricalDecisionAnalysisProofs.Finite.Sequential

/-!
# CategoricalDecisionAnalysisProofs.Finite.MultiStageFlat

**Arbitrary-horizon (`n : ℕ`) equivalence of flat and nested value, and flat optimality of
backward induction** (extending `Finite/Sequential.lean`'s two-stage C7b theorem to any
finite horizon `n`).

## Conventions

* `FinTraj S n` is the type of length-`n` state trajectories (`Unit` for `n = 0`,
  `S × FinTraj S n` for `n + 1`), carrying automatic `Fintype` and `DecidableEq` instances so
  `UncertaintyAlgebra.bind` applies at every horizon without extra finiteness proofs.
* `PolicySeq S A n` is a length-`n` sequence of Markov decision rules (`Unit` for `n = 0`,
  `(S → A) × PolicySeq S A n` for `n + 1`), with `PolicySeq.toList` mapping to `List (S → A)`
  of length `n`.
* `horizonFlatValue E step r πs s` is `E.expect (horizonTotalReward r πs s) (horizonTrajectory E step πs s)`:
  the aggregate `E` applied once to the total reward over complete `n`-step trajectories.

## Results

* **`horizonFlatValue_eq_nested`**: when `E` is reward-additive (`AdditiveAt`) at every
  transition `step s a`, the flat `n`-stage trajectory value equals `horizonPolicyValue` (the
  stage-by-stage nested value) for **every** horizon `n` and policy sequence `πs`.
* **`horizonFlatValue_le_backwardValue`**: when `E` is also monotone (`MonotoneAt`), no
  `n`-stage policy sequence has flat value above `horizonBackwardValue`.
* **`horizonFlatValue_backwardPolicy`**: the backward-induction policy attains the exact
  flat optimum over all `n`-stage policies.
* **`horizonFlatValue_optimal_expectation`** and **`horizonFlatValue_optimal_worstCase`**:
  instantiations for `distAlgebra K` (stochastic transitions) and `minAlgebra K` (set-valued
  transitions) at any horizon `n : ℕ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CategoricalDecisionAnalysisProofs

open DecisionAnalysisProofs Finset

/-- Length-`n` state trajectories. -/
def FinTraj (S : Type) : ℕ → Type
  | 0 => PUnit
  | n + 1 => S × FinTraj S n

instance instFintypeFinTraj {S : Type} [Fintype S] : ∀ n, Fintype (FinTraj S n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => @instFintypeProd S (FinTraj S n) _ (instFintypeFinTraj n)

instance instDecidableEqFinTraj {S : Type} [DecidableEq S] : ∀ n, DecidableEq (FinTraj S n)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | n + 1 => @instDecidableEqProd S (FinTraj S n) _ (instDecidableEqFinTraj n)

/-- Length-`n` sequence of Markov decision rules. -/
def PolicySeq (S A : Type) : ℕ → Type
  | 0 => PUnit
  | n + 1 => (S → A) × PolicySeq S A n

/-- Convert a `PolicySeq S A n` to a `List (S → A)`. -/
def PolicySeq.toList {S A : Type} : {n : ℕ} → PolicySeq S A n → List (S → A)
  | 0, _ => []
  | _ + 1, (π, πs) => π :: PolicySeq.toList πs

theorem PolicySeq.length_toList {S A : Type} :
    ∀ {n : ℕ} (πs : PolicySeq S A n), (PolicySeq.toList πs).length = n
  | 0, _ => rfl
  | n + 1, (_, πs) => by simp [PolicySeq.toList, PolicySeq.length_toList πs]

section MultiStage

variable {T : Type → Type} {S A K : Type} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (E : UncertaintyAlgebra T K) (step : S → A → T S) (r : S → A → S → K)

/-- The uncertain `n`-step trajectory starting from state `s` under policy sequence `πs`. -/
def horizonTrajectory : {n : ℕ} → PolicySeq S A n → S → T (FinTraj S n)
  | 0, _, _ => E.pure PUnit.unit
  | _ + 1, (π, πs), s =>
      E.bind (step s (π s)) fun s' =>
        E.bind (horizonTrajectory πs s') fun rest =>
          E.pure (s', rest)

/-- Total additive reward accumulated along an `n`-step trajectory. -/
def horizonTotalReward : {n : ℕ} → PolicySeq S A n → S → FinTraj S n → K
  | 0, _, _, _ => 0
  | _ + 1, (π, πs), s, (s', rest) => r s (π s) s' + horizonTotalReward πs s' rest

/-- The **flat** `n`-stage value of policy sequence `πs`: apply `E` once to the total reward
over complete trajectories. -/
def horizonFlatValue {n : ℕ} (πs : PolicySeq S A n) (s : S) : K :=
  E.expect (horizonTotalReward r πs s) (horizonTrajectory E step πs s)

/-- **Arbitrary-horizon flat = nested equivalence.** When `E` is reward-additive at every
transition `step s a`, the flat total-reward value equals the stage-by-stage nested value
`horizonPolicyValue` at every horizon `n : ℕ`. -/
theorem horizonFlatValue_eq_nested (hadd : ∀ s a, E.AdditiveAt (step s a)) :
    ∀ {n : ℕ} (πs : PolicySeq S A n) (s : S),
      horizonFlatValue E step r πs s = horizonPolicyValue E.expect step r (PolicySeq.toList πs) s
  | 0, σ, s => by
      have htr : horizonTotalReward r σ s = fun _ => 0 := funext fun _ => rfl
      show E.expect (horizonTotalReward r σ s) (E.pure PUnit.unit) = 0
      rw [htr, E.expect_pure]
  | n + 1, (π, πs), s => by
      have hconst : ∀ {m : ℕ} (c : K) (σ : PolicySeq S A m) (s₀ : S),
          E.expect (fun t => c + horizonTotalReward r σ s₀ t) (horizonTrajectory E step σ s₀) =
            c + horizonFlatValue E step r σ s₀ := by
        intro m
        induction m with
        | zero =>
          intro c σ s₀
          have htr : horizonTotalReward r σ s₀ = fun _ => 0 := funext fun _ => rfl
          show E.expect (fun t => c + horizonTotalReward r σ s₀ t) (E.pure PUnit.unit) =
            c + E.expect (horizonTotalReward r σ s₀) (E.pure PUnit.unit)
          rw [htr, E.expect_pure, E.expect_pure]
        | succ m ihm =>
          intro c σ s₀
          rcases σ with ⟨ρ, ρs⟩
          have htr : horizonTotalReward (n := m + 1) r (ρ, ρs) s₀ =
              fun t : S × FinTraj S m => r s₀ (ρ s₀) t.1 + horizonTotalReward r ρs t.1 t.2 :=
            funext fun ⟨_, _⟩ => rfl
          show E.expect (fun t => c + horizonTotalReward (n := m + 1) r (ρ, ρs) s₀ t)
              (E.bind (step s₀ (ρ s₀)) fun s₁ =>
                E.bind (horizonTrajectory E step ρs s₁) fun rest => E.pure (s₁, rest)) =
            c + E.expect (horizonTotalReward (n := m + 1) r (ρ, ρs) s₀)
              (E.bind (step s₀ (ρ s₀)) fun s₁ =>
                E.bind (horizonTrajectory E step ρs s₁) fun rest => E.pure (s₁, rest))
          rw [htr, E.expect_bind, E.expect_bind]
          have hstep : ∀ s₁,
              E.expect (fun t : S × FinTraj S m => c + (r s₀ (ρ s₀) t.1 + horizonTotalReward r ρs t.1 t.2))
                (E.bind (horizonTrajectory E step ρs s₁) fun rest => E.pure (s₁, rest)) =
              c + E.expect (fun t : S × FinTraj S m => r s₀ (ρ s₀) t.1 + horizonTotalReward r ρs t.1 t.2)
                (E.bind (horizonTrajectory E step ρs s₁) fun rest => E.pure (s₁, rest)) := by
            intro s₁
            rw [E.expect_bind, E.expect_bind]
            simp only [E.expect_pure]
            have hassoc : (fun rest => c + (r s₀ (ρ s₀) s₁ + horizonTotalReward r ρs s₁ rest)) =
                fun rest => (c + r s₀ (ρ s₀) s₁) + horizonTotalReward r ρs s₁ rest :=
              funext fun rest => by ring
            rw [hassoc, ihm (c + r s₀ (ρ s₀) s₁) ρs s₁, ihm (r s₀ (ρ s₀) s₁) ρs s₁]
            ring
          exact (congrArg (fun g => E.expect g (step s₀ (ρ s₀))) (funext hstep)).trans
            (hadd s₀ (ρ s₀) c _)
      have htr : horizonTotalReward (n := n + 1) r (π, πs) s =
          fun t : S × FinTraj S n => r s (π s) t.1 + horizonTotalReward r πs t.1 t.2 :=
        funext fun ⟨_, _⟩ => rfl
      show E.expect (horizonTotalReward (n := n + 1) r (π, πs) s)
          (E.bind (step s (π s)) fun s' =>
            E.bind (horizonTrajectory E step πs s') fun rest => E.pure (s', rest)) =
        horizonPolicyValue E.expect step r (PolicySeq.toList (n := n + 1) (π, πs)) s
      rw [htr, E.expect_bind]
      have hinner : ∀ s',
          E.expect (fun t : S × FinTraj S n => r s (π s) t.1 + horizonTotalReward r πs t.1 t.2)
            (E.bind (horizonTrajectory E step πs s') fun rest => E.pure (s', rest)) =
          r s (π s) s' + horizonPolicyValue E.expect step r (PolicySeq.toList πs) s' := by
        intro s'
        rw [E.expect_bind]
        simp only [E.expect_pure]
        rw [hconst (r s (π s) s') πs s', horizonFlatValue_eq_nested hadd πs s']
      simp only [PolicySeq.toList, horizonPolicyValue]
      exact congrArg (fun g => E.expect g (step s (π s))) (funext hinner)

/-- **Arbitrary-horizon flat optimality upper bound.** For any monotone, reward-additive
algebra `E`, no `n`-stage policy sequence has flat value above `horizonBackwardValue`. -/
theorem horizonFlatValue_le_backwardValue (hmono : ∀ s a, E.MonotoneAt (step s a))
    (hadd : ∀ s a, E.AdditiveAt (step s a)) {n : ℕ} (πs : PolicySeq S A n) (s : S) :
    horizonFlatValue E step r πs s ≤ horizonBackwardValue E.expect step r n s := by
  rw [horizonFlatValue_eq_nested E step r hadd πs s]
  have h := horizonPolicyValue_le_backwardValue E.expect step r (fun s a v w h => hmono s a v w h)
    (PolicySeq.toList πs) s
  rw [PolicySeq.length_toList πs] at h
  exact h

/-- The backward-induction policy sequence as a `PolicySeq S A n`. -/
def horizonBackwardPolicySeq [LinearOrder A] : (n : ℕ) → PolicySeq S A n
  | 0 => PUnit.unit
  | n + 1 =>
      (fun s => firstArgmax fun a =>
          E.expect (fun s' => r s a s' + horizonBackwardValue E.expect step r n s') (step s a),
       horizonBackwardPolicySeq n)

theorem horizonBackwardPolicySeq_toList [LinearOrder A] :
    ∀ n : ℕ, PolicySeq.toList (horizonBackwardPolicySeq E step r n) =
      horizonBackwardPolicy E.expect step r n
  | 0 => rfl
  | n + 1 => by simp [horizonBackwardPolicySeq, PolicySeq.toList, horizonBackwardPolicy,
      horizonBackwardPolicySeq_toList n]

/-- **Arbitrary-horizon flat optimality of backward induction.** Under any monotone,
reward-additive `UncertaintyAlgebra`, the backward-induction policy sequence achieves the exact
global maximum of the flat total-reward value across all `n`-stage Markov policies. -/
theorem horizonFlatValue_backwardPolicy_optimal [LinearOrder A]
    (hmono : ∀ s a, E.MonotoneAt (step s a)) (hadd : ∀ s a, E.AdditiveAt (step s a))
    {n : ℕ} (πs : PolicySeq S A n) (s : S) :
    horizonFlatValue E step r πs s ≤
      horizonFlatValue E step r (horizonBackwardPolicySeq E step r n) s := by
  have hopt : horizonFlatValue E step r (horizonBackwardPolicySeq E step r n) s =
      horizonBackwardValue E.expect step r n s := by
    rw [horizonFlatValue_eq_nested E step r hadd, horizonBackwardPolicySeq_toList,
        horizonPolicyValue_backwardPolicy]
  rw [hopt]
  exact horizonFlatValue_le_backwardValue E step r hmono hadd πs s

/-- **Arbitrary-horizon flat optimality for expectation** (`distAlgebra K`): for any stochastic
transition kernel `step`, backward induction maximises flat expected total reward over all
`n`-stage policies. -/
theorem horizonFlatValue_optimal_expectation [LinearOrder A] (step : S → A → S → K)
    (hstep : ∀ s a, StochasticKernel (fun _ : PUnit => step s a))
    {n : ℕ} (πs : PolicySeq S A n) (s : S) :
    horizonFlatValue (distAlgebra K) step r πs s ≤
      horizonFlatValue (distAlgebra K) step r (horizonBackwardPolicySeq (distAlgebra K) step r n) s :=
  horizonFlatValue_backwardPolicy_optimal (distAlgebra K) step r
    (fun s a => distAlgebra_monotoneAt fun s' => (hstep s a).1 PUnit.unit s')
    (fun s a => distAlgebra_additiveAt ((hstep s a).2 PUnit.unit)) πs s

/-- **Arbitrary-horizon flat optimality for worst case** (`minAlgebra K`): backward induction
maximises the worst-case total reward over all `n`-stage policies. -/
theorem horizonFlatValue_optimal_worstCase [LinearOrder A] (step : S → A → NonemptyFinset S)
    {n : ℕ} (πs : PolicySeq S A n) (s : S) :
    horizonFlatValue (minAlgebra K) step r πs s ≤
      horizonFlatValue (minAlgebra K) step r (horizonBackwardPolicySeq (minAlgebra K) step r n) s :=
  horizonFlatValue_backwardPolicy_optimal (minAlgebra K) step r
    (fun s a => minAlgebra_monotoneAt (step s a))
    (fun s a => minAlgebra_additiveAt (step s a)) πs s

end MultiStage

end CategoricalDecisionAnalysisProofs
