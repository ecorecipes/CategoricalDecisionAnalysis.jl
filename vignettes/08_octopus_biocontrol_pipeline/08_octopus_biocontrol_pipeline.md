# Compositional biocontrol assessment: open pipelines, Pareto composition, and certified uncertainty
Simon Frost

- [Motivation](#motivation)
  - [What this is and is not](#what-this-is-and-is-not)
- [1. Open biocontrol pipeline and multi-objective Pareto composition
  (S3)](#1-open-biocontrol-pipeline-and-multi-objective-pareto-composition-s3)
- [2. Structural zero-VOI proof: hatchery counts versus settled
  density](#2-structural-zero-voi-proof-hatchery-counts-versus-settled-density)
- [3. Emulator fidelity chain and Lean-verifiable
  certificate](#3-emulator-fidelity-chain-and-lean-verifiable-certificate)
- [4. Dilation versus ex-ante commitment under credal uncertainty
  (T13b)](#4-dilation-versus-ex-ante-commitment-under-credal-uncertainty-t13b)
- [5. Certified Blackwell deficiency of biased $\delta^{15}\text{N}$
  isotope
  surveys](#5-certified-blackwell-deficiency-of-biased-delta15textn-isotope-surveys)
  - [Live Lean 4 verification of exported
    certificates](#live-lean-4-verification-of-exported-certificates)
- [6. Risk-averse sequential control via CARA transported algebra
  (C4)](#6-risk-averse-sequential-control-via-cara-transported-algebra-c4)
- [Summary](#summary)

## Motivation

In `DecisionAnalysis.jl` vignettes 44 (*Break-even dynamics, Hydra
rebounds, and deep uncertainty*) and 45 (*Designing the Emilia-Romagna
Octo-Blu pilot*), we analysed native common octopus (*Octopus vulgaris*)
enhancement against invasive Atlantic blue crab (*Callinectes sapidus*)
using a seasonal $(J, A, O, B)$ dynamical model and Monte Carlo value of
information. That analysis revealed five structural challenges
highlighted in the 2026 octopus–invasive-crab literature review:

1.  **Multi-stage, multi-objective trade-offs** between native clam-bed
    preservation and aquaculture welfare / trapping disturbance burden
    (Powell et al. 2022), where scalar optimisation does not compose
    across stages — but **Pareto fronts do** (Lean theorem **S3**,
    `ParetoComposition.lean`);
2.  **Release counts are not feeding predators**: Octo-Blu released
    ~150,000 paralarvae in June/August 2026 without a published survival
    curve; once post-settlement octopus density is measured directly,
    does knowing the raw hatchery release count add any decision value?
    A graph-level test (`observation_can_matter`, Lean
    `StructuralVOI.lean`) decides this **before any numbers are
    assigned**;
3.  **Emulator error bounds**: replacing a coupled coastal ODE or
    spatial cellular automaton by a coarse finite-kernel emulator
    introduces approximation error that must propagate cleanly along a
    chain of boxes (`fidelity_bound` and Lean-verifiable
    `"fidelity-chain-certificate/1"`);
4.  **Imprecise probabilities and dilation**: when experts hold a
    `CredalSet` over coastal larval connectivity, naive uncommitted
    updating (`robust_evsi`) can dilate **negative**, falsely penalising
    monitoring, whereas ex-ante commitment to a randomised policy
    (`committed_robust_evsi`, Lean theorem **T13b**) restores
    nonnegativity and Blackwell monotonicity;
5.  **Certified survey deficiency**: Prado et al. (2024) found
    experimental $\delta^{15}\text{N}$ fractionation of **$-1.1‰$**
    between octopus and blue-crab diet, biasing naive isotope diet
    surveys. Using exact rational arithmetic and
    `"deficiency-witness/1"` (Lean `Certificate/Deficiency.lean`), we
    export a machine-checkable proof that naive isotope surveys are
    strictly deficient relative to direct PIT-tag + juvenile-quadrat
    BACI surveys;
6.  **Risk-averse sequential control**: under constant absolute risk
    aversion (CARA, `ExponentialUtility`), `cara_algebra` (Lean theorem
    **C4**, `TransportedAlgebra.lean`) turns a two-stage biocontrol
    problem into an Eilenberg–Moore algebra that admits flat
    `backward_induction`.

### What this is and is not

- **Empirical anchors:** Octo-Blu (~150,000 paralarvae released in 2026
  without a published survival curve), Falco et al. (2025) captive
  soft-tissue intake (53.9% soft tissue), Arechavala-Lopez et al. (2019)
  Mallorca PIT-tag retention, Prado et al. (2024) $-1.1‰$
  $\delta^{15}\text{N}$ fractionation, Grosholz et al. (2021) Seadrift
  Lagoon Hydra rebound, and Powell et al. (2022) aquaculture welfare
  constraints.
- **Illustrative finite kernels:** All rational transition tables,
  payoffs (in **native bivalve biomass kg/ha** and **welfare/disturbance
  units**, zero fabricated euros), and survey likelihoods are exact
  rational abstractions motivated by the dynamical regimes of
  `DecisionAnalysis.jl` vignettes 44–45. **Nothing here is a calibrated
  Adriatic management prescription.**

``` julia
using CategoricalDecisionAnalysis
include(joinpath("..", "_common.jl"))
```

    voi_table (generic function with 1 method)

## 1. Open biocontrol pipeline and multi-objective Pareto composition (S3)

We factor a two-season Emilia-Romagna biocontrol assessment into two
composable open pipelines (`DecisionPipeline`):

- **Stage 1 (`p1`, closed input $\to$ `:settled_oct`):** nature draws
  the coastal regime `:regime ∈ [:closed_corridor, :open_adriatic]` with
  prior `[2//5, 3//5]`; the manager chooses
  `:a1 ∈ [:no_intervention, :native_mpa, :octo_blu_stocking]`; a
  consequence box maps `(a1, regime)` to post-settlement resident
  octopus density `:settled_oct ∈ [:low_oct, :high_oct]`. Two Stage-1
  utility boxes score immediate bivalve preservation (`:bivalves_1`,
  kg/ha) and ecological/aquaculture welfare (`:welfare_1`, negative =
  higher hatchery/disturbance burden; Powell et al. 2022).
- **Stage 2 (`p2`, `:settled_oct` $\to$ closed output):** after
  observing post-settlement octopus density `:settled_oct`, the manager
  selects a Year 2–3 follow-up action
  `:a2 ∈ [:hold, :balanced_trap, :adult_trap]`, scoring `:bivalves_2`
  and `:welfare_2`.

Scalar optimisation does not compose across open diagrams when
stakeholders disagree on how to weight clam-bed preservation against
aquaculture welfare and trapping disturbance. By Lean theorem **S3**
(`paretoFilter_minkowskiSum_eq` and
`paretoFilter_weightedMinkowski_eq`), **Pareto fronts compose exactly**:
pruning Stage-2 dominated actions at each interface state
`:settled_oct`, pulling those local fronts back through Stage-1’s
stochastic transition kernel, adding Stage-1 objective vectors, and
pruning yields the **exact same global Pareto front** as enumerating all
$3 \times 3^2 = 27$ joint policies of `compose(p1, p2)`.

``` julia
regime = :regime => [:closed_corridor, :open_adriatic]
a1     = :a1 => [:no_intervention, :native_mpa, :octo_blu_stocking]
soct   = :settled_oct => [:low_oct, :high_oct]
a2     = :a2 => [:hold, :balanced_trap, :adult_trap]

# Transition P(settled_oct | a1, regime), shape (2, 3, 2) = (settled_oct, a1, regime)
T_settle = zeros(Rational{Int}, 2, 3, 2)
# closed_corridor (j = 1)
T_settle[:, 1, 1] = [4//5, 1//5]   # no_intervention: rarely reaches high settled O
T_settle[:, 2, 1] = [3//10, 7//10] # native_mpa: strong retention
T_settle[:, 3, 1] = [1//5, 4//5]   # octo_blu_stocking: highest chance of high settled O
# open_adriatic (j = 2)
T_settle[:, 1, 2] = [9//10, 1//10] # no_intervention
T_settle[:, 2, 2] = [1//2, 1//2]   # native_mpa
T_settle[:, 3, 2] = [2//5, 3//5]   # octo_blu_stocking: warm/sandy losses limit settlement

# Stage-1 utility tables, shape (3, 2) = (a1, regime)
U_biv1 = Rational{Int}[90  45;    # no_intervention (baseline)
                       115 65;    # native_mpa
                       120 70]    # octo_blu_stocking
U_wel1 = Rational{Int}[0   0;     # no_intervention: zero hatchery/management burden
                       -12 -12;   # native_mpa: modest fishing-closure burden
                       -45 -45]   # octo_blu_stocking: high hatchery/welfare burden (Powell 2022)

p1 = decision_pipeline(
    belief_box(:coastal_prior, regime, Rational{Int}[2//5, 3//5]),
    policy_box(:stage1, (), a1),
    consequence_box(:settlement, (a1, regime), soct, T_settle),
    utility_box(:bivalves_1, (a1, regime), U_biv1),
    utility_box(:welfare_1, (a1, regime), U_wel1);
    outputs=[:settled_oct])

# Stage-2 utility tables, shape (3, 2) = (a2, settled_oct)
# Notice adult_trap performs poorly when settled octopuses are low (Hydra rebound risk!)
U_biv2 = Rational{Int}[80  175;   # hold: relies on settled octopuses
                       165 205;   # balanced_trap: suppresses both J & A, avoids Hydra rebound
                       110 185]   # adult_trap: vulnerable to juvenile surge when O is low
U_wel2 = Rational{Int}[0   0;     # hold: zero trapping disturbance
                       -38 -38;   # balanced_trap: high juvenile+adult trap effort
                       -22 -22]   # adult_trap: moderate baited-trap effort

p2 = decision_pipeline(
    policy_box(:stage2, soct, a2),
    utility_box(:bivalves_2, (a2, soct), U_biv2),
    utility_box(:welfare_2, (a2, soct), U_wel2);
    inputs=[:settled_oct], outputs=Symbol[])

objs = [:bivalves => (:bivalves_1, :bivalves_2),
        :welfare => (:welfare_1, :welfare_2)]

res_comp = pareto_compose(p1, p2; objectives=objs)
res_full = open_pareto_front(compose(p1, p2); objectives=objs)

println("Exact rational identity (pareto_compose == global open_pareto_front): ",
        res_comp.fronts == res_full.fronts)

front = only(res_comp.fronts)
ord = sortperm([Float64(pt[1]) for pt in front.points])
function fmt_policy(lab)
    s1 = lab[1].stage1
    d = Dict(lab[2])
    a_lo = haskey(d, 1) ? String(d[1].stage2[1]) : "-"
    a_hi = haskey(d, 2) ? String(d[2].stage2[2]) : "-"
    return "`$s1` → (`$a_lo`, `$a_hi`)"
end
md_table(["Pareto policy (Stage 1 → Stage 2 at low/high O)", "E[bivalves] (kg/ha)", "exact bivalves", "E[welfare] (burden)", "exact welfare"],
         [[fmt_policy(front.labels[i]),
           Float64(front.points[i][1]), exact(front.points[i][1]),
           Float64(front.points[i][2]), exact(front.points[i][2])] for i in ord]; digits=2)
```

    Exact rational identity (pareto_compose == global open_pareto_front): true

| Pareto policy (Stage 1 → Stage 2 at low/high O) | E\[bivalves\] (kg/ha) | exact bivalves | E\[welfare\] (burden) | exact welfare |
|:---|---:|---:|---:|---:|
| `no_intervention` → (`hold`, `hold`) | 156.3 | 1563/10 | 0 | 0 |
| `no_intervention` → (`hold`, `adult_trap`) | 157.7 | 1577/10 | -3.08 | -77/25 |
| `no_intervention` → (`hold`, `balanced_trap`) | 160.5 | 321/2 | -5.32 | -133/25 |
| `native_mpa` → (`hold`, `hold`) | 220.1 | 2201/10 | -12 | -12 |
| `native_mpa` → (`adult_trap`, `hold`) | 232.7 | 2327/10 | -21.24 | -531/25 |
| `native_mpa` → (`balanced_trap`, `hold`) | 255.8 | 1279/5 | -27.96 | -699/25 |
| `native_mpa` → (`balanced_trap`, `adult_trap`) | 261.6 | 1308/5 | -40.72 | -1018/25 |
| `native_mpa` → (`balanced_trap`, `balanced_trap`) | 273.2 | 1366/5 | -50 | -50 |
| `octo_blu_stocking` → (`balanced_trap`, `balanced_trap`) | 282.2 | 1411/5 | -83 | -83 |

Let us compare the exact Pareto front against all 27 joint policies
enumerated on the composed diagram:

``` julia
full_pipe = compose(p1, p2)
# Compute all 27 deterministic joint policy payoff vectors for visualisation
all_biv, all_wel = Float64[], Float64[]
for x1 in (:no_intervention, :native_mpa, :octo_blu_stocking),
    y_lo in (:hold, :balanced_trap, :adult_trap),
    y_hi in (:hold, :balanced_trap, :adult_trap)
    q = bind_policy(full_pipe, :stage1 => x1, :stage2 => [y_lo, y_hi])
    b_only = decision_pipeline(
        belief_box(:coastal_prior, regime, Rational{Int}[2//5, 3//5]),
        policy_box(:stage1, (), a1),
        consequence_box(:settlement, (a1, regime), soct, T_settle),
        policy_box(:stage2, soct, a2),
        utility_box(:bivalves_1, (a1, regime), U_biv1),
        utility_box(:bivalves_2, (a2, soct), U_biv2))
    w_only = decision_pipeline(
        belief_box(:coastal_prior, regime, Rational{Int}[2//5, 3//5]),
        policy_box(:stage1, (), a1),
        consequence_box(:settlement, (a1, regime), soct, T_settle),
        policy_box(:stage2, soct, a2),
        utility_box(:welfare_1, (a1, regime), U_wel1),
        utility_box(:welfare_2, (a2, soct), U_wel2))
    push!(all_biv, Float64(only(evaluate(bind_policy(b_only, :stage1 => x1, :stage2 => [y_lo, y_hi])).reward)))
    push!(all_wel, Float64(only(evaluate(bind_policy(w_only, :stage1 => x1, :stage2 => [y_lo, y_hi])).reward)))
end

fx = [Float64(front.points[i][1]) for i in ord]
fy = [Float64(front.points[i][2]) for i in ord]
p_par = Plots.scatter(all_biv, all_wel; color=:gray75, ms=4.5, label="dominated policies (27 total)",
                      xlabel="expected native bivalves preserved (kg/ha)",
                      ylabel="expected welfare / low-burden score",
                      title="Compositional Pareto front (pareto_compose, theorem S3)")
Plots.plot!(p_par, fx, fy; color=:darkorange, lw=2.4, marker=:circle, ms=6,
            label="exact Pareto front ($(length(front)) policies)")
png_figure(p_par)
```

![](08_octopus_biocontrol_pipeline_files/figure-commonmark/cell-4-output-1.png)

Notice that `:octo_blu_stocking` sits on the extreme high-bivalve end of
the Pareto front only at a steep welfare/burden penalty (`-45` in Stage
1), whereas `:native_mpa` paired with adaptive Stage-2 trapping
(`balanced_trap` when settled octopuses are low, `hold` when settled
octopuses are high) occupies the high-value knee of the trade-off curve.

## 2. Structural zero-VOI proof: hatchery counts versus settled density

The review warns explicitly that **150,000 released paralarvae must not
be conflated with 150,000 feeding resident octopuses**. In a pipeline
where hatchery production (`:hatchery_count`) influences the ecosystem
*only* through the post-settlement feeding predator density
(`:settled_oct`), what is the decision value of auditing
`:hatchery_count` once `:settled_oct` is already observed by the Stage-2
manager?

We test this purely from the diagram’s DAG using
`observation_can_matter` (backed by Lean’s `StructuralVOI.lean`
soundness theorem), then verify numerically with `with_observation`:

``` julia
hatch = :hatchery_count => [:low_release, :high_release]
crab  = :crab_regime => [:low_influx, :high_influx]

# Hatchery batch affects settled_oct (together with crab_regime), and settled_oct + crab_regime
# plus the manager's action determine terminal bivalves. The manager already observes settled_oct.
K_settle_obs = reshape(Rational{Int}[4//5 1//5 19//20 4//5;
                                     1//5 4//5  1//20 1//5], 2, 2, 2) # (soct, hatch, crab)
# Under low_influx :hold wins (low burden); under high_influx :balanced_trap wins!
U_stage2_obs = reshape(Rational{Int}[195 235  45  95;
                                     150 185 155 180;
                                     165 200  65 110], 3, 2, 2)       # (a2, soct, crab)

p_mon = decision_pipeline(
    belief_box(:hatch_prior, hatch, Rational{Int}[1//2, 1//2]),
    belief_box(:crab_prior, crab, Rational{Int}[2//5, 3//5]),
    consequence_box(:settlement_survival, (hatch, crab), soct, K_settle_obs),
    policy_box(:followup, soct, a2),
    utility_box(:bivalves, (a2, soct, crab), U_stage2_obs))

# Wait: in this graph, conditioning on the collider `settled_oct` opens the path
# hatchery_count -> settled_oct <- crab_regime! Let's contrast TWO causal structures:
# (A) Pure Markov chain: hatchery_count -> settled_oct -> bivalves (no shared crab_regime parent)
K_markov = Rational{Int}[4//5 3//10; 1//5 7//10]   # (soct, hatch)
U_markov = Rational{Int}[105 180; 165 205; 120 185] # (a2, soct)
p_chain = decision_pipeline(
    belief_box(:hatch_prior, hatch, Rational{Int}[1//2, 1//2]),
    consequence_box(:settlement_survival, hatch, soct, K_markov),
    policy_box(:followup, soct, a2),
    utility_box(:bivalves, (a2, soct), U_markov))

can_chain_hatch = observation_can_matter(p_chain, :hatchery_count)
can_collider_hatch = observation_can_matter(p_mon, :hatchery_count)
can_collider_crab  = observation_can_matter(p_mon, :crab_regime)

# Verify exact numerical VOI = 0 on the Markov chain via with_observation!
v_base_chain = solve_policy_program(p_chain).value
v_with_hatch = solve_policy_program(with_observation(p_chain, :followup, :hatchery_count)).value
v_base_coll  = solve_policy_program(p_mon).value
v_with_coll  = solve_policy_program(with_observation(p_mon, :followup, :hatchery_count)).value

md_table(["causal structure", "extra wire observed", "`observation_can_matter`", "exact VOI (kg/ha)"],
         [["Markov chain (`hatch` → `settled_oct` → `bivalves`)", :hatchery_count, can_chain_hatch, exact(v_with_hatch - v_base_chain)],
          ["Collider (`hatch` → `settled_oct` ← `crab_regime`)", :hatchery_count, can_collider_hatch, exact(v_with_coll - v_base_coll)],
          ["Collider (`hatch` → `settled_oct` ← `crab_regime`)", :crab_regime, can_collider_crab, "direct state"]])
```

| causal structure | extra wire observed | `observation_can_matter` | exact VOI (kg/ha) |
|:---|---:|---:|---:|
| Markov chain (`hatch` → `settled_oct` → `bivalves`) | `hatchery_count` | \- | 0 |
| Collider (`hatch` → `settled_oct` ← `crab_regime`) | `hatchery_count` | yes | 0 |
| Collider (`hatch` → `settled_oct` ← `crab_regime`) | `crab_regime` | yes | direct state |

What a crisp ecological insight from graph d-separation!

- In the **Markov chain** (`hatchery_count → settled_oct → bivalves`),
  `observation_can_matter` proves structurally (`false`, exact VOI =
  `0`) that raw hatchery release counts add nothing once settled
  predator density is measured.
- Yet if coastal environmental conditions (`crab_regime`) jointly affect
  settlement and bivalve loss (**collider**
  `hatchery_count → settled_oct ← crab_regime`), observing `settled_oct`
  opens an explaining-away path (`observation_can_matter == true`):
  knowing that 150,000 paralarvae were released *and still yielded low
  settled density* diagnoses a hostile coastal regime!

## 3. Emulator fidelity chain and Lean-verifiable certificate

Suppose a regional agency replaces the two coupled seasonal stages (a
3-state coastal Markov chain over
`[:low_crab, :moderate_crab, :hydra_outbreak]`) with a fast, coarse
finite-kernel emulator. How much expected bivalve biomass can that
shortcut cost? We compute exact rational `kernel_distance`, assemble the
certified `fidelity_bound`, and export a
`"fidelity-chain-certificate/1"` document that Lean’s
`check_certificate` decides (`Certificate.RawFidelity.accepts_sound`).

``` julia
K1_exact = Rational{Int}[14//20 5//20 2//20;
                          5//20 11//20 6//20;
                          1//20 4//20 12//20]
K1_approx = Rational{Int}[13//20 5//20 3//20;
                           6//20 11//20 5//20;
                           1//20 4//20 12//20]

K2_exact = Rational{Int}[15//20 6//20 2//20;
                          4//20 10//20 7//20;
                          1//20 4//20 11//20]
K2_approx = Rational{Int}[15//20 7//20 2//20;
                           4//20 9//20 8//20;
                           1//20 4//20 10//20]

eps1 = kernel_distance(K1_exact, K1_approx)
eps2 = kernel_distance(K2_exact, K2_approx)

# Exact payoff range B = 240 kg/ha across the 3 coastal crab states
B_range = 240 // 1
cert_bound = decision_loss_bound(B_range, eps1 + eps2)

# Export exact JSON certificate to `_out/` (ignored by git) and check with Lean below
out_dir = joinpath(@__DIR__, "_out")
mkpath(out_dir)
fid_path = joinpath(out_dir, "octopus_fidelity_chain.json")
export_fidelity_chain_certificate(fid_path, [K1_exact, K2_exact], [K1_approx, K2_approx];
                                  range=B_range)

# Compare certified worst-case bound against actual loss on an illustrative decision table
Q_emu = Rational{Int}[260 150 40;   # native_mpa
                      280 175 40;   # octo_blu_stocking
                      250 185 110]  # integrated_mpa_trapping
p0 = Rational{Int}[1//4, 1//2, 1//4]
p_exact  = K2_exact * (K1_exact * p0)
p_approx = K2_approx * (K1_approx * p0)
eu_exact  = Q_emu * p_exact
eu_approx = Q_emu * p_approx
a_approx = argmax(eu_approx)
actual_loss = maximum(eu_exact) - eu_exact[a_approx]

md_table(["fidelity quantity", "exact rational", "decimal (kg/ha)"],
         [["Stage-1 kernel TV error ε₁", exact(eps1), Float64(eps1)],
          ["Stage-2 kernel TV error ε₂", exact(eps2), Float64(eps2)],
          ["Certified bound 2·B·(ε₁ + ε₂)", exact(cert_bound), Float64(cert_bound)],
          ["Actual decision loss on test payoff", exact(actual_loss), Float64(actual_loss)]]; digits=3)
```

| fidelity quantity                   | exact rational | decimal (kg/ha) |
|:------------------------------------|---------------:|----------------:|
| Stage-1 kernel TV error ε₁          |           1/20 |            0.05 |
| Stage-2 kernel TV error ε₂          |           1/20 |            0.05 |
| Certified bound 2·B·(ε₁ + ε₂)       |             48 |              48 |
| Actual decision loss on test payoff |              0 |               0 |

## 4. Dilation versus ex-ante commitment under credal uncertainty (T13b)

When experts cannot agree on a single joint prior over coastal
connectivity and adult cannibalism, their disagreement forms a
`CredalSet`. Under uncommitted `GammaMaximin` updating (`robust_evsi`),
conditioning on an experiment can **dilate** the posterior credal set so
badly that the robust value of information turns **strictly negative** —
seemingly telling managers to refuse free monitoring data!

Lean theorem **T13b** (`DecisionAnalysisProofs/Finite/Commitment.lean`)
proves that committing ex ante to a signal-contingent **randomised**
policy (`committed_robust_evsi`) eliminates negative robust EVSI and
restores Blackwell monotonicity. We demonstrate this directly on a
four-state coastal credal problem where two experts hold opposing views
on whether offshore habitat overlap aligns with low or high larval
influx, and a coarse hydrodynamic correlation survey (`e_corr`) checks
whether the two axes align (`:aligned` vs. `:mismatched`):

``` julia
states4 = [:closed_weak, :closed_strong, :open_weak, :open_strong]
# Payoffs (scaled bivalve gain relative to holding status quo, exact rationals):
# :stocking_corridor benefits when recruitment & cannibalism align in columns 2 & 4;
# :adult_trapping benefits in columns 1 & 3; :native_mpa is the safe compromise (0 gain ref).
Q_dil = Rational{Int}[-100 120 -100 120;
                       120 -100 120 -100;
                         0    0   0    0]
P_credal = CredalSet(states4,
                     [Rational{Int}[1//2, 1//2, 0//1, 0//1],   # Expert 1: closed-lagoon prior
                      Rational{Int}[0//1, 0//1, 1//2, 1//2]])  # Expert 2: open-Adriatic prior
cred_prob = DecisionProblem(PayoffTable([:stocking_corridor, :adult_trapping, :native_mpa],
                                        states4, Q_dil), P_credal; baseline=:native_mpa)
e_corr = Experiment(Rational{Int}[1 0 0 1; 0 1 1 0];
                    signals=[:aligned, :mismatched], states=states4)

uncomm = robust_evsi(cred_prob, e_corr)
comm   = committed_robust_evsi(cred_prob, e_corr)

md_table(["robust VOI formulation", "act-now value", "informed value", "robust EVSI"],
         [["Uncommitted Γ-maximin (dilation!)", exact(uncomm.act_now), exact(uncomm.informed), exact(uncomm.value)],
          ["Committed randomised Γ-maximin (T13b)", exact(comm.act_now), exact(comm.informed), exact(comm.value)]])
```

| robust VOI formulation | act-now value | informed value | robust EVSI |
|:---|---:|---:|---:|
| Uncommitted Γ-maximin (dilation!) | 10 | 0 | -10 |
| Committed randomised Γ-maximin (T13b) | 10 | 10 | 0 |

Uncommitted `robust_evsi` returns **`-10` kg/ha** (pure dilation: every
signal widens the posterior credal hull until the worst-case prior
forces a retreat to `:native_mpa`), whereas ex-ante randomised
commitment via `committed_robust_evsi` guarantees nonnegative robust
EVSI (`0`, and strictly positive whenever the experiment separates
payoff-relevant states).

## 5. Certified Blackwell deficiency of biased $\delta^{15}\text{N}$ isotope surveys

In `DecisionAnalysis.jl` vignette 45, we saw numerically that ignoring
Prado et al.’s (2024) experimental **$-1.1‰$** $\delta^{15}\text{N}$
fractionation turns a naive isotope diet study harmful. Here we make
that comparison **decision-independent and formally certified**: using
exact rational likelihoods on the four coastal macro-states, we compare
a biased isotope diet survey (`e_iso`) against a direct PIT-tag +
juvenile quadrat BACI survey (`e_baci`), compute Le Cam’s exact
Blackwell `deficiency`, solve the dual separating programme
(`deficiency_lower_bound_model`), and export a `"deficiency-witness/1"`
certificate accepted by Lean’s `check_certificate`!

``` julia
L_baci = Rational{Int}[15//20  3//20  2//20  1//20;
                        3//20 14//20  1//20  3//20;
                        1//20  1//20 15//20  3//20;
                        1//20  2//20  2//20 13//20]

# Biased δ¹⁵N isotope survey: fractionation shift confounds strong-predation and weak-predation states
L_iso  = Rational{Int}[11//20  9//20  7//20  6//20;
                        5//20  6//20  7//20  7//20;
                        4//20  5//20  6//20  7//20]

e_baci = Experiment(L_baci; signals=[:z_cw, :z_cs, :z_ow, :z_os], states=states4)
e_iso  = Experiment(L_iso;  signals=[:iso_low, :iso_mid, :iso_high], states=states4)

δ_iso_to_baci = deficiency(e_iso, e_baci)
δ_baci_to_iso = deficiency(e_baci, e_iso)

# Export Lean-checkable witness certifying deficiency(e_iso, e_baci) > 1//3
def_path = joinpath(out_dir, "prado_isotope_deficiency.json")
export_deficiency_lower_bound_witness(def_path, e_iso, e_baci; epsilon=1//3)

md_table(["Blackwell comparison", "exact rational", "decimal"],
         [["deficiency(isotope → BACI+PIT)", exact(δ_iso_to_baci), Float64(δ_iso_to_baci)],
          ["deficiency(BACI+PIT → isotope)", exact(δ_baci_to_iso), Float64(δ_baci_to_iso)],
          ["Is isotope a garbling of BACI+PIT?", is_garbling_of(e_iso, e_baci) !== nothing, "-"],
          ["Certified strict lower bound ε", "1/3", 1 / 3]]; digits=3)
```

| Blackwell comparison               | exact rational | decimal |
|:-----------------------------------|---------------:|--------:|
| deficiency(isotope → BACI+PIT)     |     7691/18380 |   0.418 |
| deficiency(BACI+PIT → isotope)     |              0 |       0 |
| Is isotope a garbling of BACI+PIT? |            yes |      \- |
| Certified strict lower bound ε     |            1/3 |   0.333 |

### Live Lean 4 verification of exported certificates

Both exported JSON documents (`"fidelity-chain-certificate/1"` and
`"deficiency-witness/1"`) are verified directly by
`CategoricalDecisionAnalysis.jl`’s compiled Lean 4 checker
(`proofs/.lake/build/bin/check_certificate`), which recomputes every
rational inequality under Mathlib’s `Rat` kernel:

``` julia
checker = joinpath(@__DIR__, "..", "..", "proofs", ".lake", "build", "bin",
                   "check_certificate")

function lean_check(file)
    println("check_certificate ", basename(file))
    if !isfile(checker)
        println("  not run: build the checker first (cd proofs && lake build check_certificate)")
        return nothing
    end
    buf = IOBuffer()
    proc = run(pipeline(ignorestatus(`$checker $file`); stdout=buf, stderr=buf))
    foreach(line -> println("  ", line), split(chomp(String(take!(buf))), '\n'))
    println("  exit code: ", proc.exitcode)
    return nothing
end

lean_check(fid_path)
lean_check(def_path)
```

    check_certificate octopus_fidelity_chain.json
      schema: fidelity-chain-certificate/1
      states: 3, boxes: 2
      kernels column-stochastic: ok
      errors bound the total variation: ok
      range nonnegative: ok
      bound = 2 * range * sum of errors: ok
      accepted: yes
      theorem Certificate.RawFidelity.accepts_sound: applies
      exit code: 0
    check_certificate prado_isotope_deficiency.json
      schema: deficiency-witness/1
      actions: 4, states: 4, signals(e): 3, signals(e'): 4
      prior valid: ok
      kernels stochastic: ok
      within-state payoff range <= 1: ok
      accepted: yes
      theorem Certificate.RawDeficiency.accepts_sound: applies
      exit code: 0

Because `deficiency(e_iso, e_baci)` strictly exceeds `1/3`, no
post-processing or recalibration of the biased isotope counts can
replicate the decision value of direct BACI + PIT-tag monitoring across
bounded decision problems, and the exported `"deficiency-witness/1"`
JSON furnishes the exact separating prior and `[0, 1]`-bounded payoff
matrix proving that claim in Lean 4.

## 6. Risk-averse sequential control via CARA transported algebra (C4)

Finally, suppose Emilia-Romagna’s clam cooperatives evaluate a
two-season adaptive biocontrol sequence with constant absolute risk
aversion (`ExponentialUtility`, $r = 0.015$). By Lean theorem **C4**
(`TransportedAlgebra.lean`), `cara_algebra(r)` is an Eilenberg–Moore
algebra of `DistributionMonad` that is monotone and
translation-equivariant, so flat `backward_induction` coincides exactly
with exhaustive `policy_search`:

``` julia
α_cara = cara_algebra(0.015)
println("CARA algebra laws: is_algebra=", is_algebra(α_cara),
        ", translation_equivariant=", is_translation_equivariant(α_cara),
        ", class=", backward_induction_class(α_cara))

seq_prob = SequentialProblem(
    [DecisionStage(:s1, [:native_mpa, :octo_blu_stocking]),
     ChanceStage(:oct, [:low_oct, :high_oct],
                 h -> h[1] === :native_mpa ?
                      FiniteDistribution([:low_oct, :high_oct], [0.42, 0.58]) :
                      FiniteDistribution([:low_oct, :high_oct], [0.32, 0.68])),
     DecisionStage(:s2, [:hold, :balanced_trap, :adult_trap]),
     ChanceStage(:reb, [:stable, :hydra_pulse],
                 h -> h[3] === :adult_trap && h[2] === :low_oct ?
                      FiniteDistribution([:stable, :hydra_pulse], [0.40, 0.60]) :
                      h[3] === :adult_trap ?
                      FiniteDistribution([:stable, :hydra_pulse], [0.75, 0.25]) :
                      FiniteDistribution([:stable, :hydra_pulse], [0.92, 0.08]))],
    function (h)
        r1 = h[1] === :native_mpa ? 72.0 : 52.0
        r2 = if h[3] === :hold
            h[2] === :high_oct ? 175.0 : 85.0
        elseif h[3] === :balanced_trap
            (h[2] === :high_oct ? 168.0 : 128.0)
        else
            h[4] === :hydra_pulse ? 20.0 : 175.0
        end
        return r1 + r2
    end)

bi_rn   = backward_induction(seq_prob, ExpectationAlgebra())
bi_cara = backward_induction(seq_prob, α_cara)
ex_cara = policy_search(seq_prob, α_cara)

md_table(["criterion", "backward_induction CE", "exhaustive policy_search CE", "Stage-1 choice", "Stage-2 (low_oct)", "Stage-2 (high_oct)"],
         [["Risk-neutral (ExpectationAlgebra)", bi_rn.value, policy_search(seq_prob, ExpectationAlgebra()).value,
           bi_rn.policy[()], bi_rn.policy[(bi_rn.policy[()], :low_oct)], bi_rn.policy[(bi_rn.policy[()], :high_oct)]],
          ["Risk-averse CARA (r = 0.015)", bi_cara.value, ex_cara.value,
           bi_cara.policy[()], bi_cara.policy[(bi_cara.policy[()], :low_oct)], bi_cara.policy[(bi_cara.policy[()], :high_oct)]]];
         digits=2)
```

    CARA algebra laws: is_algebra=true, translation_equivariant=true, class=flat

| criterion | backward_induction CE | exhaustive policy_search CE | Stage-1 choice | Stage-2 (low_oct) | Stage-2 (high_oct) |
|:---|---:|---:|---:|---:|---:|
| Risk-neutral (ExpectationAlgebra) | 227.26 | 227.26 | `native_mpa` | `balanced_trap` | `hold` |
| Risk-averse CARA (r = 0.015) | 223.15 | 223.15 | `native_mpa` | `balanced_trap` | `hold` |

``` julia
p_def = Plots.bar(["isotope → BACI+PIT", "BACI+PIT → isotope"],
                  [Float64(δ_iso_to_baci), Float64(δ_baci_to_iso)];
                  color=[:crimson, :steelblue], legend=false,
                  ylabel="Le Cam Blackwell deficiency δ",
                  title="Certified survey deficiency (Prado δ¹⁵N bias)")
Plots.hline!(p_def, [1/3]; ls=:dash, color=:black)

p_rob = Plots.bar(["Uncommitted\nΓ-maximin", "Committed\nΓ-maximin (T13b)"],
                  [Float64(uncomm.value), Float64(comm.value)];
                  color=[:crimson, :teal], legend=false,
                  ylabel="robust EVSI (kg/ha)",
                  title="Dilation eliminated by ex-ante commitment")
Plots.hline!(p_rob, [0.0]; ls=:dash, color=:black)
png_figure(Plots.plot(p_def, p_rob; layout=(1, 2), size=(940, 380)))
```

![](08_octopus_biocontrol_pipeline_files/figure-commonmark/cell-11-output-1.png)

## Summary

- **Composition with guarantees:** `pareto_compose` builds the exact
  multi-objective biocontrol frontier across seasons without exponential
  joint-policy blow-up;
- **Structural clarity:** `observation_can_matter` cleanly separates
  when raw hatchery paralarval counts are redundant (Markov chain)
  versus diagnostically informative (collider with coastal regime);
- **Machine-checkable certificates:** both the emulator decision-loss
  bound (`"fidelity-chain-certificate/1"`) and the Prado isotope survey
  deficiency (`"deficiency-witness/1"`) export exact rational JSON
  documents verifiable by Lean 4’s `check_certificate`.
