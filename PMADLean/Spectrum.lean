module

public import PMADLean.Axioms
public import PMADLean.Dynamics
public import PMADLean.Metrics
public import PMADLean.Probability
public import PMADLean.Renormalization
public import PMADLean.Incompleteness
public import PMADLean.Vorticity

@[expose] public section

namespace PMADLean.Spectrum

open BigOperators Filter Matrix Complex MeasureTheory Topology ComplexConjugate
open PMADLean.Axioms
open PMADLean.Dynamics
open PMADLean.Metrics
open PMADLean.Probability
open PMADLean.Renormalization
open PMADLean.Incompleteness
open PMADLean.Vorticity

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Frequency-resolved dynamic stiffness operator `K_eff(D_A, ω)` parameterized by effective
    coarse-grained dimensionality `D_A` and probe frequency `ω`. -/
abbrev DynamicStiffnessOperator (N : Type*) := ℝ → ℝ → Matrix N N ℝ

/-- General spectral scan configuration parameterized by effective dimension `D_A`,
    domain-of-validity cutoff `ω_max`, grid resolution `steps`, and resonance tolerance `tol`. -/
structure SpectralScanConfig where
  D_A     : ℝ
  ω_max   : ℝ
  steps   : ℕ
  tol     : ℝ
  h_ω     : 0 < ω_max
  h_steps : 0 < steps
  h_tol   : 0 < tol

/-- Frequency step size Δω = ω_max / steps. -/
noncomputable def SpectralScanConfig.Δω (cfg : SpectralScanConfig) : ℝ :=
  cfg.ω_max / (cfg.steps : ℝ)

/-- Discrete sample frequency ω_k = k * Δω inside [0, ω_max]. -/
noncomputable def SpectralScanConfig.freqAt (cfg : SpectralScanConfig) (k : ℕ) : ℝ :=
  (k : ℝ) * cfg.Δω

/-- Resonance condition at `(D_A, ω)`: the dynamic stiffness determinant drops within `tol` of zero. -/
noncomputable def IsResonanceHit
    (K_eff : DynamicStiffnessOperator N) (D_A ω tol : ℝ) : Prop :=

  |(K_eff D_A ω).det| ≤ tol

/-- Finite list of resonance hit frequencies across the discretized band `[0, ω_max]`. -/
noncomputable def resonanceScan
    (K_eff : DynamicStiffnessOperator N) (cfg : SpectralScanConfig) : List ℝ :=
  open Classical in
  ((List.range (cfg.steps + 1)).map cfg.freqAt).filter (fun ω => IsResonanceHit K_eff cfg.D_A ω cfg.tol)

/-- Scale-invariant normalized mode overlap `|⟨v₁, v₂⟩| / (‖v₁‖ ‖v₂‖)` built directly on
    `Metrics.phaseInnerProduct` and `Metrics.phaseNorm` between a visible mode `v₁` (at `D₁`)
    and an auxiliary-dimension mode `v₂` (at `D₂`). -/
noncomputable def normalizedModeOverlap (v₁ v₂ : N → ℝ) : ℝ :=

  |phaseInnerProduct v₁ v₂| / (phaseNorm v₁ * phaseNorm v₂)

/-- Cross-dimensional portal coupling predicate: two modes at effective dimensions `D₁` and `D₂`
    exhibit active mixing within band `[0, ω_max]` when their resonance frequencies lie within `Δω`
    and their normalized mode overlap is strictly positive. -/
def HasCrossDimensionalOverlap
    (v₁ v₂ : N → ℝ) (ω₁ ω₂ Δω : ℝ) : Prop :=

  |ω₁ - ω₂| ≤ Δω ∧ 0 < normalizedModeOverlap v₁ v₂

/-! ### Core Spectral, RG, and Cross-Dimensional Theorems -/

/-- Every frequency returned by `resonanceScan` lies inside the valid band `[0, ω_max]`
    and satisfies the determinant zero-crossing condition `|det K_eff(D_A, ω)| ≤ tol`. -/
theorem resonanceScan_mem_spec
    (K_eff : DynamicStiffnessOperator N) (cfg : SpectralScanConfig) {ω : ℝ}
    (h_mem : ω ∈ resonanceScan K_eff cfg) :
    0 ≤ ω ∧ ω ≤ cfg.ω_max ∧ IsResonanceHit K_eff cfg.D_A ω cfg.tol := by
  classical
  simp only [resonanceScan, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq] at h_mem
  rcases h_mem with ⟨⟨k, hk_lt, rfl⟩, h_hit⟩
  have h_steps_pos : (0 : ℝ) < cfg.steps := Nat.cast_pos.mpr cfg.h_steps
  have h_Δω_nonneg : 0 ≤ cfg.Δω := div_nonneg (le_of_lt cfg.h_ω) (le_of_lt h_steps_pos)
  refine ⟨mul_nonneg (Nat.cast_nonneg k) h_Δω_nonneg, ?_, h_hit⟩
  have hk_le : (k : ℝ) ≤ (cfg.steps : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp hk_lt)
  calc
    (k : ℝ) * cfg.Δω ≤ (cfg.steps : ℝ) * (cfg.ω_max / (cfg.steps : ℝ)) :=
      mul_le_mul_of_nonneg_right hk_le h_Δω_nonneg
    _ = cfg.ω_max := mul_div_cancel₀ cfg.ω_max (ne_of_gt h_steps_pos)

/-- Domain-of-validity monotonicity via `Renormalization.rg_flow_c_theorem_analog`:
    across positive energy scale updates `0 < Ω₁ ≤ Ω₂`, the effective attractor dimensionality
    `D_A` undergoes strict monotonic compression (`D_A(Ω₂) ≤ D_A(Ω₁)`). -/
theorem effective_dimension_ir_settling
    {M : Type*} [Fintype M] (μ_spectrum : M → ℝ) {Ω₁ Ω₂ : ℝ}
    (h_Ω₁ : 0 < Ω₁) (h_step : Ω₁ ≤ Ω₂) :
    AttractorDimensionality μ_spectrum Ω₂ ≤ AttractorDimensionality μ_spectrum Ω₁ :=
  rg_flow_c_theorem_analog μ_spectrum Ω₁ Ω₂ h_Ω₁ h_step

omit [DecidableEq N] in
/-- Substrate spectral capacity bound via `Metrics.attractor_dimensionality_bounds`:
    for any scale `Ω`, the effective dimensionality `D_A` lies in `[0, |M|]`. -/
theorem effective_dimension_capacity_bounds
    {M : Type*} [Fintype M] (μ_spectrum : M → ℝ) (Ω : ℝ) :
    0 ≤ AttractorDimensionality μ_spectrum Ω ∧
    AttractorDimensionality μ_spectrum Ω ≤ (Fintype.card M : ℝ) :=
  attractor_dimensionality_bounds μ_spectrum Ω

/-- If a stiffness operator `K_eff` is strictly nonsingular (`|det| > tol`) above the IR cutoff `ω_max`,
    no spurious resonance modes appear outside the domain of validity. -/
theorem no_resonances_above_cutoff
    (K_eff : DynamicStiffnessOperator N) (D_A ω_max tol ω : ℝ)
    (h_above : ω_max < ω)
    (h_stiff_uv : ∀ ω' > ω_max, tol < |(K_eff D_A ω').det|) :
    ¬ IsResonanceHit K_eff D_A ω tol := by
  unfold IsResonanceHit
  exact not_le.mpr (h_stiff_uv ω h_above)

/-- Regularized Compliance Bridge via `Metrics.compliance_metric_diagonal_bound`:
    when the dynamic stiffness matrix `K_eff D_A ω` takes diagonal normal-mode form `diagonal d`
    (`d i ≥ 0`), regularizing with any positive compliance floor `ε > 0` (such as `CLVComplianceFloor`)
    produces a non-singular `EmergentComplianceMetric` bounded above by `ε⁻¹`. -/
theorem dynamic_stiffness_compliance_bound
    (K_eff : DynamicStiffnessOperator N) (D_A ω ε : ℝ) (h_ε : 0 < ε)
    (d : N → ℝ) (hd : ∀ i, 0 ≤ d i)
    (h_diag : K_eff D_A ω = diagonal d) :
    ∀ i, (EmergentComplianceMetric (K_eff D_A ω) ε h_ε) i i ≤ ε⁻¹ := by
  rw [h_diag]
  exact compliance_metric_diagonal_bound ε h_ε d hd

omit [DecidableEq N] in
/-- Symmetry and non-negativity of normalized cross-dimensional mode overlap. -/
theorem normalizedModeOverlap_comm (v₁ v₂ : N → ℝ) :
    normalizedModeOverlap v₁ v₂ = normalizedModeOverlap v₂ v₁ := by
  unfold normalizedModeOverlap phaseInnerProduct
  have h_ip : (∑ i : N, v₁ i * v₂ i) = (∑ i : N, v₂ i * v₁ i) :=
    Finset.sum_congr rfl (fun i _ => mul_comm (v₁ i) (v₂ i))
  rw [h_ip, mul_comm (phaseNorm v₁) (phaseNorm v₂)]

omit [DecidableEq N] in
theorem normalizedModeOverlap_nonneg (v₁ v₂ : N → ℝ) :
    0 ≤ normalizedModeOverlap v₁ v₂ := by
  unfold normalizedModeOverlap
  exact div_nonneg (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

omit [DecidableEq N] in
/-- Orthogonal modes (`phaseInnerProduct v₁ v₂ = 0`) yield zero cross-dimensional portal overlap,
    preventing dark-sector / hidden-channel mixing even at degenerate frequencies. -/
theorem orthogonal_modes_decouple (v₁ v₂ : N → ℝ) (ω₁ ω₂ Δω : ℝ)
    (h_orth : phaseInnerProduct v₁ v₂ = 0) :
    ¬ HasCrossDimensionalOverlap v₁ v₂ ω₁ ω₂ Δω := by
  unfold HasCrossDimensionalOverlap normalizedModeOverlap
  rw [h_orth, abs_zero, zero_div]
  intro ⟨_, h_pos⟩
  exact lt_irrefl 0 h_pos

omit [Fintype N] [DecidableEq N] in
/-- Active Cross-Dimensional Mixing via `Incompleteness.resonance_modulation_of_manifold_evolution`:
    a strictly stronger cross-dimensional resonance weight (`R i j > R i k`) under
    `UbiquitousResonance` strictly amplifies the effective force modulation on the visible sector. -/
theorem cross_dimensional_resonance_modulation
    (ω_vis : N → ℝ) (ϕ_hid : N → ℝ) (i j k : N)
    (κ : ℝ) (hκ : 0 < κ) (R : N → N → ℝ) (hR : UbiquitousResonance N R)
    (h_force_j : EmergentEffectiveForce
      (fun v' (ϕ_h : N → ℝ) => DynamicSpatialAdjacency (fun _ _ => κ) R v' j * ϕ_h j) ϕ_hid i =
      DynamicSpatialAdjacency (fun _ _ => κ) R i j * ϕ_hid i)
    (h_force_k : EmergentEffectiveForce
      (fun v' (ϕ_h : N → ℝ) => DynamicSpatialAdjacency (fun _ _ => κ) R v' k * ϕ_h j) ϕ_hid i =
      DynamicSpatialAdjacency (fun _ _ => κ) R i k * ϕ_hid i)
    (h_res : R i j > R i k)
    (h_ϕ : ϕ_hid i > 0) :
    VisibleSubmanifoldEvolution ω_vis
      (fun v => EmergentEffectiveForce
        (fun v' (ϕ_h : N → ℝ) => DynamicSpatialAdjacency (fun _ _ => κ) R v' j * ϕ_h j) ϕ_hid v) 0 i >
    VisibleSubmanifoldEvolution ω_vis
      (fun v => EmergentEffectiveForce
        (fun v' (ϕ_h : N → ℝ) => DynamicSpatialAdjacency (fun _ _ => κ) R v' k * ϕ_h j) ϕ_hid v) 0 i :=
  resonance_modulation_of_manifold_evolution ω_vis ϕ_hid i j k κ hκ R hR h_force_j h_force_k h_res h_ϕ

/-- Direct bridge to `Incompleteness.visible_submanifold_decoupling_limit`:
    when cross-dimensional interaction from auxiliary-dimension modes `Nhid` (`D_A ≠ 4`)
    vanishes on the visible submanifold `Nvis` (`dHint_dphi i ϕ_hid = 0`), the projected
    visible submanifold evolution collapses cleanly back to isolated driver quasienergies `ω_vis`. -/
theorem visible_sector_spectral_decoupling
    {Nvis Nhid : Type*}
    (ω_vis : Nvis → ℝ) (dHint_dphi : Nvis → (Nhid → ℝ) → ℝ)
    (ϕ_hid : Nhid → ℝ) (i : Nvis)
    (h_decouple : dHint_dphi i ϕ_hid = 0) :
    VisibleSubmanifoldEvolution ω_vis (EmergentEffectiveForce dHint_dphi ϕ_hid) 0 i = ω_vis i :=
  visible_submanifold_decoupling_limit ω_vis dHint_dphi ϕ_hid i h_decouple (fun _ => rfl)

end PMADLean.Spectrum

