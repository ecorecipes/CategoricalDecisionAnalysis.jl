import CategoricalDecisionAnalysisProofs.Finite.RegretCoarsening

/-!
# SA-PASS shadow module: Regret under state-space coarsening

Claim `cda.regret-coarsening`, from `Finite/RegretCoarsening.lean`.
Splits C6 into four independent shadows: exact coarsening gap (`evpi - evppi`), laxity and
monotonicity under repeated coarsening, the exact zero-loss coarsening equivalence, and
agreement between joint-form and normalised coarse expected regret.
-/

set_option autoImplicit false

namespace CategoricalDecisionAnalysisProofs.Shadows.RegretCoarsening

open Finset DecisionAnalysisProofs CategoricalDecisionAnalysisProofs

abbrev Candidate : Prop :=
  (∀ {A Θ C K : Type} [Fintype A] [Nonempty A] [Fintype Θ] [Fintype C] [DecidableEq C]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (u : A → Θ → K) (p : Θ → K) (f : Θ → C) (a : A),
      coarseExpectedRegret u p f a = partialValue u p f - expectedUtility u p a ∧
      expectedRegret u p a - coarseExpectedRegret u p f a = evpi u p - evppi u p f) ∧
  (∀ {A Θ C C' K : Type} [Fintype A] [Nonempty A] [Fintype Θ] [DecidableEq Θ]
      [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (u : A → Θ → K) (p : Θ → K) (f : Θ → C) (h : C → C') (a : A),
      (NonnegPrior p →
        coarseExpectedRegret u p f a ≤ expectedRegret u p a ∧
        (∀ c, coarseRegret u p f a c ≤ ∑ θ, if f θ = c then p θ * regret u a θ else 0) ∧
        coarseExpectedRegret u p id a = expectedRegret u p a) ∧
      coarseExpectedRegret u p (h ∘ f) a ≤ coarseExpectedRegret u p f a ∧
      coarseExpectedRegret u p (fun _ => ()) a = actNowValue u p - expectedUtility u p a) ∧
  (∀ {A Θ C K : Type} [Fintype A] [Nonempty A] [Fintype Θ] [Fintype C] [DecidableEq C]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (u : A → Θ → K) (p : Θ → K) (f : Θ → C) (a : A),
      NonnegPrior p →
      (coarseExpectedRegret u p f a = expectedRegret u p a ↔
        ∀ c, ∃ b, ∀ θ, f θ = c → 0 < p θ → ∀ a', u a' θ ≤ u b θ)) ∧
  (∀ {A Θ C K : Type} [Fintype A] [Nonempty A] [Fintype Θ] [Fintype C] [DecidableEq C]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (u : A → Θ → K) (p : Θ → K) (f : Θ → C) (a : A),
      NonnegPrior p →
      expectedRegret (coarseMeanPayoff u p f) (coarsePrior p f) a = coarseExpectedRegret u p f a)

/-- C6 gap identity: fine minus coarse expected regret equals `evpi - evppi f` independently of action `a`. -/
abbrev Shadow1 : Prop :=
  ∀ {A Θ C K : Type} [Fintype A] [Nonempty A] [Fintype Θ] [Fintype C] [DecidableEq C]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (u : A → Θ → K) (p : Θ → K) (f : Θ → C) (a : A),
    coarseExpectedRegret u p f a = partialValue u p f - expectedUtility u p a ∧
    expectedRegret u p a - coarseExpectedRegret u p f a = evpi u p - evppi u p f

/-- C6 laxity and monotonicity: coarsening lowers expected regret cell-by-cell and monotonically along `h ∘ f`. -/
abbrev Shadow2 : Prop :=
  ∀ {A Θ C C' K : Type} [Fintype A] [Nonempty A] [Fintype Θ] [DecidableEq Θ]
    [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (u : A → Θ → K) (p : Θ → K) (f : Θ → C) (h : C → C') (a : A),
    (NonnegPrior p →
      coarseExpectedRegret u p f a ≤ expectedRegret u p a ∧
      (∀ c, coarseRegret u p f a c ≤ ∑ θ, if f θ = c then p θ * regret u a θ else 0) ∧
      coarseExpectedRegret u p id a = expectedRegret u p a) ∧
    coarseExpectedRegret u p (h ∘ f) a ≤ coarseExpectedRegret u p f a ∧
    coarseExpectedRegret u p (fun _ => ()) a = actNowValue u p - expectedUtility u p a

/-- C6 zero-loss equivalence: coarsening preserves expected regret iff every cell has a common optimal action on positive-prior states. -/
abbrev Shadow3 : Prop :=
  ∀ {A Θ C K : Type} [Fintype A] [Nonempty A] [Fintype Θ] [Fintype C] [DecidableEq C]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (u : A → Θ → K) (p : Θ → K) (f : Θ → C) (a : A),
    NonnegPrior p →
    (coarseExpectedRegret u p f a = expectedRegret u p a ↔
      ∀ c, ∃ b, ∀ θ, f θ = c → 0 < p θ → ∀ a', u a' θ ≤ u b θ)

/-- Normalised conditional-mean coarse expected regret equals joint-form `coarseExpectedRegret`. -/
abbrev Shadow4 : Prop :=
  ∀ {A Θ C K : Type} [Fintype A] [Nonempty A] [Fintype Θ] [Fintype C] [DecidableEq C]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (u : A → Θ → K) (p : Θ → K) (f : Θ → C) (a : A),
    NonnegPrior p →
    expectedRegret (coarseMeanPayoff u p f) (coarsePrior p f) a = coarseExpectedRegret u p f a

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2.1
theorem forward4 : Candidate → Shadow4 := fun hc => hc.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate :=
  fun s1 s2 s3 s4 => ⟨s1, s2, s3, s4⟩

/-- SA-PASS anchor: `Finite/RegretCoarsening.lean` proves `Candidate`. -/
theorem anchor : Candidate := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A Θ C K _ _ _ _ _ _ _ _ u p f a
    exact ⟨coarseExpectedRegret_eq u p f a, expectedRegret_sub_coarseExpectedRegret u p f a⟩
  · intro A Θ C C' K _ _ _ _ _ _ _ _ _ _ _ u p f h a
    exact ⟨fun hp =>
        ⟨coarseExpectedRegret_le_expectedRegret u hp f a,
         fun c => coarseRegret_le u hp f a c,
         coarseExpectedRegret_id u hp a⟩,
      coarseExpectedRegret_comp_le u p f h a,
      coarseExpectedRegret_const u p a⟩
  · intro A Θ C K _ _ _ _ _ _ _ _ u p f a hp
    exact coarseExpectedRegret_eq_expectedRegret_iff u hp f a
  · intro A Θ C K _ _ _ _ _ _ _ _ u p f a hp
    exact expectedRegret_coarseMeanPayoff u hp f a

end CategoricalDecisionAnalysisProofs.Shadows.RegretCoarsening
