import DecisionAnalysisProofs.Finite.Deficiency
import DecisionAnalysisProofs.Certificate.Check

/-!
# CategoricalDecisionAnalysisProofs.Certificate.Deficiency

The checker for `"deficiency-witness/1"` (implementing the roadmap item motivated by S1a):
a self-contained lower-bound certificate proving that `deficiency(e, e') > epsilon` (equivalently
`¬ IsDeficientWithin e e' epsilon`) without trusting the LP solver!

## The document

* `e`: likelihood matrix of `e` (rows = signals of `e`, columns = states);
* `e_prime`: likelihood matrix of `e'` (rows = signals of `e'`, columns = states);
* `epsilon`: claimed strict lower bound on `deficiency(e, e')`;
* `payoff`: separating payoff table (rows = actions, columns = states) whose within-state
  spread is at most `1` (`∀ θ a a', u a θ - u a' θ ≤ 1`);
* `prior`: probability distribution over states;
* `gap`: claimed value gap `valueWithInformation u p e' - valueWithInformation u p e`.

## Soundness

* **`RawDeficiency.accepts_sound`**: if `checkDeficiency r = true`, then
  `¬ IsDeficientWithin r.e r.e' r.epsilon` (proved directly from T6a
  `IsDeficientWithin.valueWithInformation_le` with `B = 1`).
-/

set_option autoImplicit false

namespace CategoricalDecisionAnalysisProofs.Certificate

open DecisionAnalysisProofs DecisionAnalysisProofs.Certificate

/-- A decoded `"deficiency-witness/1"` document. -/
structure RawDeficiency where
  /-- Likelihood of `e`: rows = signals of `e`, columns = states. -/
  e : List (List ℚ)
  /-- Likelihood of `e'`: rows = signals of `e'`, columns = states. -/
  ePrime : List (List ℚ)
  /-- Claimed strict lower bound `ε` (we certify `¬ IsDeficientWithin e e' ε`). -/
  epsilon : ℚ
  /-- Separating payoff table: rows = actions, columns = states, within-state range ≤ 1. -/
  payoff : List (List ℚ)
  /-- Probability prior over states. -/
  prior : List ℚ
  /-- Claimed value gap `valueWithInformation(e') - valueWithInformation(e)`. -/
  gap : ℚ

def RawDeficiency.nStates (r : RawDeficiency) : ℕ := r.prior.length
def RawDeficiency.nActions (r : RawDeficiency) : ℕ := r.payoff.length
def RawDeficiency.nSignalsE (r : RawDeficiency) : ℕ := r.e.length
def RawDeficiency.nSignalsEPrime (r : RawDeficiency) : ℕ := r.ePrime.length

def RawDeficiency.u (r : RawDeficiency) : Fin r.nActions → Fin r.nStates → ℚ :=
  table r.payoff r.nActions r.nStates

def RawDeficiency.p (r : RawDeficiency) : Fin r.nStates → ℚ :=
  vec r.prior r.nStates

def RawDeficiency.ke (r : RawDeficiency) : Fin r.nStates → Fin r.nSignalsE → ℚ :=
  kernelOf r.e r.nStates r.nSignalsE

def RawDeficiency.kePrime (r : RawDeficiency) : Fin r.nStates → Fin r.nSignalsEPrime → ℚ :=
  kernelOf r.ePrime r.nStates r.nSignalsEPrime

/-- What the deficiency-lower-bound checker decides. -/
def RawDeficiency.Accepts (r : RawDeficiency) : Prop :=
  if h : 0 < r.nActions then
    letI : Nonempty (Fin r.nActions) := ⟨⟨0, h⟩⟩
    rect r.e r.nSignalsE r.nStates = true ∧
    rect r.ePrime r.nSignalsEPrime r.nStates = true ∧
    rect r.payoff r.nActions r.nStates = true ∧
    NonnegPrior r.p ∧ NormalisedPrior r.p ∧
    StochasticKernel r.ke ∧ StochasticKernel r.kePrime ∧
    (∀ (θ : Fin r.nStates) (a a' : Fin r.nActions), r.u a θ - r.u a' θ ≤ 1) ∧
    r.gap = valueWithInformation r.u r.p r.kePrime - valueWithInformation r.u r.p r.ke ∧
    r.epsilon < r.gap
  else False

instance RawDeficiency.instDecidableAccepts (r : RawDeficiency) : Decidable r.Accepts := by
  unfold RawDeficiency.Accepts; infer_instance

/-- The deficiency-lower-bound checker run by `lake exe check_certificate`. -/
def checkDeficiency (r : RawDeficiency) : Bool := decide r.Accepts

theorem RawDeficiency.nonempty_of_accepts {r : RawDeficiency} (h : checkDeficiency r = true) :
    Nonempty (Fin r.nActions) := by
  have h' : r.Accepts := of_decide_eq_true h
  unfold RawDeficiency.Accepts at h'
  split_ifs at h' with hpos
  exact ⟨⟨0, hpos⟩⟩

/-- **Soundness of the deficiency-lower-bound certificate checker.** If `checkDeficiency r = true`,
then `e` cannot simulate `e'` to within total variation `r.epsilon` (i.e. `deficiency(e, e') > ε`). -/
theorem RawDeficiency.accepts_sound {r : RawDeficiency} (h : checkDeficiency r = true) :
    ¬ IsDeficientWithin r.ke r.kePrime r.epsilon := by
  have h' : r.Accepts := of_decide_eq_true h
  unfold RawDeficiency.Accepts at h'
  split_ifs at h' with hpos
  letI : Nonempty (Fin r.nActions) := ⟨⟨0, hpos⟩⟩
  obtain ⟨-, -, -, hp0, hp1, he, he', hB, hval, hlt⟩ := h'
  intro hdef
  have hle := hdef.valueWithInformation_le he.2 he'.2 r.u hp0 hp1 hB
  linarith

end CategoricalDecisionAnalysisProofs.Certificate
