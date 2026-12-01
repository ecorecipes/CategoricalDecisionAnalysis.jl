import CategoricalDecisionAnalysisProofs.Finite.PolicyProgramme
import CategoricalDecisionAnalysisProofs.Finite.ParetoComposition
import CategoricalDecisionAnalysisProofs.Certificate.Policy
import CategoricalDecisionAnalysisProofs.Certificate.Fidelity
import CategoricalDecisionAnalysisProofs.Certificate.Deficiency

/-!
# SA-PASS shadow module: Policy LP compiler, Pareto-front composition, and certificate checkers

Claim `cda.policy-pareto-certificates`, from `Finite/PolicyProgramme.lean`,
`Finite/ParetoComposition.lean`, `Certificate/Policy.lean`, `Certificate/Fidelity.lean`,
and `Certificate/Deficiency.lean`.
Decomposes compiler correctness, S3 multi-objective Pareto composition, and all three JSON
certificate checkers into four atomic shadows.
-/

set_option autoImplicit false

namespace CategoricalDecisionAnalysisProofs.Shadows.PolicyParetoAndCertificates

open Finset DecisionAnalysisProofs CategoricalDecisionAnalysisProofs
  CategoricalDecisionAnalysisProofs.Certificate

abbrev Candidate : Prop :=
  (∀ {A Θ Z K : Type} [Fintype A] [Nonempty A] [DecidableEq A] [Fintype Θ] [Fintype Z]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (u : A → Θ → K) (p : Θ → K) (e : Θ → Z → K) (π : Z → A → K) (v : Z → K),
      policyValue u p e π = ∑ θ, p θ * ∑ a, garble e π θ a * u a θ ∧
      ((∃ d : Z → A, StochasticKernel (deterministic d : Z → A → K) ∧
          policyValue u p e (deterministic d) = valueWithInformation u p e) ∧
        ∀ π' : Z → A → K, StochasticKernel π' →
          policyValue u p e π' ≤ valueWithInformation u p e) ∧
      (StochasticKernel π → DualFeasible u p e v → policyValue u p e π = ∑ z, v z →
        policyValue u p e π = valueWithInformation u p e ∧
        ∀ π' : Z → A → K, StochasticKernel π' → policyValue u p e π' ≤ policyValue u p e π) ∧
      ((StochasticKernel π ∧ ∀ z a, π z a = 0 ∨ π z a = 1) ↔
        ∃ d : Z → A, π = deterministic d)) ∧
  (∀ {k : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (A B : Finset (Fin k → K)) (ls : List (K × Finset (Fin k → K)))
      (w : Fin k → K) (x : Fin k → K),
      (∀ z ∈ A, z ∈ paretoFilter A ∨ ∃ y ∈ paretoFilter A, VecDom y z) ∧
      paretoFilter (paretoFilter A) = paretoFilter A ∧
      paretoFilter (minkowskiSum (paretoFilter A) (paretoFilter B)) =
        paretoFilter (minkowskiSum A B) ∧
      ((∀ p ∈ ls, 0 ≤ p.1 ∧ p.2.Nonempty) →
        paretoFilter (weightedMinkowski (ls.map fun p => (p.1, paretoFilter p.2))) =
          paretoFilter (weightedMinkowski ls)) ∧
      ((∀ i, 0 < w i) → x ∈ A → (∀ y ∈ A, ∑ i, w i * y i ≤ ∑ i, w i * x i) →
        x ∈ paretoFilter A)) ∧
  ((∀ r : RawPolicy, (h : checkPolicy r = true) →
      letI : Nonempty (Fin r.payoff.length) := RawPolicy.nonempty_of_accepts h
      r.value = valueWithInformation r.u r.p r.e ∧ policyValue r.u r.p r.e r.π = r.value ∧
        ∀ π' : Fin r.likelihood.length → Fin r.payoff.length → ℚ, StochasticKernel π' →
          policyValue r.u r.p r.e π' ≤ r.value) ∧
   (∀ (r : RawFidelity), checkFidelity r = true →
      ∀ (m : ℕ) (u : Fin (m + 1) → Fin r.nStates → ℚ),
        (∀ a x x', u a x - u a x' ≤ r.range) →
        ∀ (p₀ : Fin r.nStates → ℚ), NonnegPrior p₀ → NormalisedPrior p₀ →
        ∀ (a : Fin (m + 1)), IsBayes u (push p₀ (chain (r.triples.map fun t => t.2.1))) a →
        actNowValue u (push p₀ (chain (r.triples.map fun t => t.1))) -
          expectedUtility u (push p₀ (chain (r.triples.map fun t => t.1))) a ≤ r.bound)) ∧
  (∀ r : RawDeficiency, checkDeficiency r = true →
    Nonempty (Fin r.nActions) ∧ ¬ IsDeficientWithin r.ke r.kePrime r.epsilon)

/-- One-decision policy LP compiler correctness: objective equality, exact deterministic attainment of `valueWithInformation`, primal-dual soundness, and binary bijection. -/
abbrev Shadow1 : Prop :=
  ∀ {A Θ Z K : Type} [Fintype A] [Nonempty A] [DecidableEq A] [Fintype Θ] [Fintype Z]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (u : A → Θ → K) (p : Θ → K) (e : Θ → Z → K) (π : Z → A → K) (v : Z → K),
    policyValue u p e π = ∑ θ, p θ * ∑ a, garble e π θ a * u a θ ∧
    ((∃ d : Z → A, StochasticKernel (deterministic d : Z → A → K) ∧
        policyValue u p e (deterministic d) = valueWithInformation u p e) ∧
      ∀ π' : Z → A → K, StochasticKernel π' →
        policyValue u p e π' ≤ valueWithInformation u p e) ∧
    (StochasticKernel π → DualFeasible u p e v → policyValue u p e π = ∑ z, v z →
      policyValue u p e π = valueWithInformation u p e ∧
      ∀ π' : Z → A → K, StochasticKernel π' → policyValue u p e π' ≤ policyValue u p e π) ∧
    ((StochasticKernel π ∧ ∀ z a, π z a = 0 ∨ π z a = 1) ↔
      ∃ d : Z → A, π = deterministic d)

/-- S3 Pareto-front composition: external stability, idempotence, Minkowski-sum and weighted-pullback commutation, and positive scalarisation soundness. -/
abbrev Shadow2 : Prop :=
  ∀ {k : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A B : Finset (Fin k → K)) (ls : List (K × Finset (Fin k → K)))
    (w : Fin k → K) (x : Fin k → K),
    (∀ z ∈ A, z ∈ paretoFilter A ∨ ∃ y ∈ paretoFilter A, VecDom y z) ∧
    paretoFilter (paretoFilter A) = paretoFilter A ∧
    paretoFilter (minkowskiSum (paretoFilter A) (paretoFilter B)) =
      paretoFilter (minkowskiSum A B) ∧
    ((∀ p ∈ ls, 0 ≤ p.1 ∧ p.2.Nonempty) →
      paretoFilter (weightedMinkowski (ls.map fun p => (p.1, paretoFilter p.2))) =
        paretoFilter (weightedMinkowski ls)) ∧
    ((∀ i, 0 < w i) → x ∈ A → (∀ y ∈ A, ∑ i, w i * y i ≤ ∑ i, w i * x i) →
      x ∈ paretoFilter A)

/-- Soundness of `"policy-certificate/1"` and `"fidelity-chain-certificate/1"` JSON checkers. -/
abbrev Shadow3 : Prop :=
  (∀ r : RawPolicy, (h : checkPolicy r = true) →
    letI : Nonempty (Fin r.payoff.length) := RawPolicy.nonempty_of_accepts h
    r.value = valueWithInformation r.u r.p r.e ∧ policyValue r.u r.p r.e r.π = r.value ∧
      ∀ π' : Fin r.likelihood.length → Fin r.payoff.length → ℚ, StochasticKernel π' →
        policyValue r.u r.p r.e π' ≤ r.value) ∧
  (∀ (r : RawFidelity), checkFidelity r = true →
    ∀ (m : ℕ) (u : Fin (m + 1) → Fin r.nStates → ℚ),
      (∀ a x x', u a x - u a x' ≤ r.range) →
      ∀ (p₀ : Fin r.nStates → ℚ), NonnegPrior p₀ → NormalisedPrior p₀ →
      ∀ (a : Fin (m + 1)), IsBayes u (push p₀ (chain (r.triples.map fun t => t.2.1))) a →
      actNowValue u (push p₀ (chain (r.triples.map fun t => t.1))) -
        expectedUtility u (push p₀ (chain (r.triples.map fun t => t.1))) a ≤ r.bound)

/-- Soundness of `"deficiency-witness/1"`: accepted witnesses prove `¬ IsDeficientWithin r.ke r.kePrime r.epsilon`. -/
abbrev Shadow4 : Prop :=
  ∀ r : RawDeficiency, checkDeficiency r = true →
    Nonempty (Fin r.nActions) ∧ ¬ IsDeficientWithin r.ke r.kePrime r.epsilon

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2.1
theorem forward4 : Candidate → Shadow4 := fun hc => hc.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate :=
  fun s1 s2 s3 s4 => ⟨s1, s2, s3, s4⟩

/-- SA-PASS anchor: `PolicyProgramme.lean`, `ParetoComposition.lean`, `Policy.lean`, `Fidelity.lean`, and `Deficiency.lean`. -/
theorem anchor : Candidate := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro A Θ Z K _ _ _ _ _ _ _ _ u p e π v
    exact ⟨policyValue_eq_expectedUtility u p e π,
      policyProgramme_optimum u p e,
      fun hπ hv heq => policy_certificate_sound u p e hπ hv heq,
      isBinaryPolicy_iff_exists_deterministic π⟩
  · intro k K _ _ _ A B ls w x
    exact ⟨exists_mem_paretoFilter_ge A,
      paretoFilter_idempotent A,
      paretoFilter_minkowskiSum_eq A B,
      fun hw => paretoFilter_weightedMinkowski_eq ls hw,
      fun hw hx hmax => scalarisation_mem_paretoFilter hw hx hmax⟩
  · intro r h
    letI : Nonempty (Fin r.payoff.length) := RawPolicy.nonempty_of_accepts h
    exact RawPolicy.accepts_sound h
  · intro r h m u hB p₀ hp₀ hp₀1 a ha
    exact RawFidelity.accepts_sound h m u hB p₀ hp₀ hp₀1 a ha
  · intro r h
    exact ⟨RawDeficiency.nonempty_of_accepts h, RawDeficiency.accepts_sound h⟩

end CategoricalDecisionAnalysisProofs.Shadows.PolicyParetoAndCertificates
