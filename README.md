# PMAD-lean: Formal Verification of Phase-Mediated Attractor Dynamics

[![Zenodo](https://zenodo.org/badge/DOI/10.5281/zenodo.18511169.svg)](https://doi.org/10.5281/zenodo.18511169)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0005--5585--0584-brightgreen)](https://orcid.org/0009-0005-5585-0584)
[![SSRN](https://img.shields.io/badge/SSRN-10.2139/ssrn.6837299-brightblue)](https://dx.doi.org/10.2139/ssrn.6837299)
[![iNSpire HEP](https://img.shields.io/badge/iNSpire%20HEP-3167050-brightred)](https://inspirehep.net/authors/3167050)


An open-source mathematical repository containing the formal machine-checked verification of **Phase-Mediated Attractor Dynamics (PMAD)**, coded and verified using the **Lean 4** interactive theorem prover and the **Mathlib** ecosystem (and compiling Physlib postulates)

This library codifies the theoretical foundations presented in the companion manuscript, demonstrating that classical metric spacetime geometry, emergent effective force fields, and quantum measurement statistics (the Born rule) arise natively as reductions of non-autonomous phase-space attractor selection rather than fundamental postulates.

## Repository Status
* **Toolchain Snapshot:** `v4.37.0` (Aligned with Mathlib's modular infrastructure)
* **Compilation Status:** 100% Successful Pass (`12,060 jobs built clean`)
* **Logical Cloture:** Fully mathematically closed without placeholders (`sorry`-free core)

## Automated Kernel Smuggling & Axiom Audit (`scripts/audit_smuggling.lean`)

To verify axiom transparency and separate pure dynamical/algebraic derivations from explicit cross-theory constitutive bridge equalities (linking PMAD operators to `Physlib` and `PhyslibAlpha`), the repository includes a kernel-level Lean 4 metaprogramming audit across all 10 modules (`lake env lean scripts/audit_smuggling.lean`):

| Audit Layer | Metric | Count | Notes |
|---|---|---:|---|
| **Kernel `Expr` Audit** | Non-generated theorems audited | **297** | Across all 10 `PMADLean` modules (excluding projections & `sizeOf` lemmas) |
| **Kernel `Expr` Audit** | Pure derivations (`0` bridge eqs / axioms) | **268** | **90.2%** of theorems require no constitutive equality hypotheses |
| **Kernel `Expr` Audit** | `[ACTIVE_CONSTITUTIVE_EQ]` hypotheses | **31** | Genuine cross-theory interface dictionaries (`Physlib`, `PhyslibAlpha`, `ClusterSeed`) |
| **Kernel `Expr` Audit** | `[LEGACY_CONSTITUTIVE_EQ]` hypotheses | **0** | All superseded `Vorticity.lean` `h_inverse_eval` scaffolding eliminated |
| **Kernel `Expr` Audit** | `[KERNEL_UNUSED]` hypotheses | **2** | Both are explicit `_`-prefixed regime context binders (`_h_stable`, `_h_omega`) |
| **Kernel Axiom Audit** | Non-standard / custom axioms | **0** | `Lean.collectAxioms` confirms only `propext`, `Classical.choice`, `Quot.sound` |
| **Source AST Audit** | Total `Prop` hypotheses inspected | **610** | `578` directly used, `0` `UNUSED_CANDIDATE`, `317` referenced cross-file |

---

## Formal Verification Dependency Graph

Below is the strict dependency architecture certified by the Lean compiler kernel. Rather than isolating individual definitions, this pipeline maps the actual **logical transport arrows** from micro phase axioms down to macroscopic spacetime geometries:

### 📦 Axioms.lean (Foundations)
<details open>
<summary><b>View Module Elements (5 items)</b></summary>

```text
┌─── [Axioms.lean] ──────────────────────────────────────────────────┐
│  ├─ ⚙️ [DEF]  PhaseState                     
│  ├─ ⚙️ [DEF]  Trajectory                     
│  ├─ ⚙️ [DEF]  IsDynamicallyStable            
│  ├─ ⚙️ [DEF]  AttractorSet                   
│  ├─ ⚙️ [DEF]  UbiquitousResonance            
└──────────────────────────────────────────────────────────────────────┘
```
</details>

```text
       │
       ▼ [Cross-Module Dependency Pipeline]
```
### 📦 Dynamics.lean (Attractor Convergence)
<details open>
<summary><b>View Module Elements (61 items)</b></summary>

```text
┌─── [Dynamics.lean] ──────────────────────────────────────────────────┐
│  ├─ ⚙️ [DEF]  IsPmadFlow                      ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  IsAdmissibleAttractor          
│  ├─ ⚙️ [DEF]  PhaseFlowDerivative             ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  PhaseSpaceOccupationDensity     ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  WeaveVertexType                 ➔ Outbound to: Vorticity.mutation
│  ├─ ⚙️ [DEF]  ClusterSeed                    
│  ├─ ⚙️ [DEF]  mutate_seed                    
│  ├─ ⚙️ [DEF]  laurent_space_eval             
│  ├─ ⚙️ [DEF]  laurent_state_evaluation        ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  laurent_seed_envelope          
│  ├─ ⚙️ [DEF]  IsLaurentShielded               ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  IsClassOneStable                ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  IsGloballyAcyclic              
│  ├─ ⚙️ [DEF]  IsLocallyAcyclicAt             
│  ├─ ⚙️ [DEF]  IsKuramotoSyncFlow              ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  KuramotoJacobian                ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  TimeAveragedStiffnessMatrix     ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  IsVariationalSolution           ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  stableSubspace                 
│  ├─ ⚙️ [DEF]  neutralSubspace                
│  ├─ ⚙️ [DEF]  unstableSubspace               
│  ├─ ⚙️ [DEF]  CovariantTangentSplitting       ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  shearedCoupling                
│  ├─ ⚙️ [DEF]  shearedTrajectory               ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  shearedOmega                   
│  ├─ ⚙️ [DEF]  shearedNoise                   
│  ├─ ⚙️ [DEF]  shearedStableVec               
│  ├─ ⚙️ [DEF]  shearedUnstableVec             
│  ├─ ⬜ [TRIV] shearedTrajectory_is_pmad_flow 
│  ├─ ⬜ [TRIV] sheared_jacobian_apply         
│  ├─ ⬜ [TRIV] sheared_jacobian_stable_eigen  
│  ├─ ⬜ [TRIV] sheared_jacobian_unstable_eigen 
│  ├─ 🔥 [CORE] kuramoto_jacobian_on_gauge_orbit  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] uniform_jacobian_zero_sum_eigenvalue  ➔ Outbound to: Axioms.Trajectory
│  ├─ ⬜ [TRIV] kuramoto_gronwall_contraction  
│  ├─ 🔥 [CORE] uniform_variational_sum_conserved  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] uniform_variational_zero_sum_contraction  ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  uniform_kuramoto_tangent_splitting  ➔ Outbound to: Axioms.Trajectory
│  ├─ ⬜ [TRIV] sheared_variational_zero_unique 
│  ├─ ⚙️ [DEF]  sheared_kuramoto_tangent_splitting 
│  ├─ 🔥 [CORE] kuramoto_detuning_spectral_contraction  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] kuramoto_flow_converges_to_attractor  ➔ Outbound to: Axioms.AttractorSet, Axioms.PhaseState, Axioms.Trajectory
│  ├─ 🔥 [CORE] kuramoto_sync_flow_converges_to_attractor  ➔ Outbound to: Axioms.AttractorSet, Axioms.PhaseState
│  ├─ ⬜ [TRIV] jordan_ineq_nonneg             
│  ├─ 🔥 [CORE] kuramoto_gauge_orbit_forward_invariant  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] kuramoto_attractor_carries_clv_splitting  ➔ Outbound to: Axioms.Trajectory
│  ├─ ⬜ [TRIV] jordan_signed_mul_sin          
│  ├─ 🔥 [CORE] uniform_kuramoto_detuning_to_dissipation  ➔ Outbound to: Axioms.Trajectory, Axioms.UbiquitousResonance
│  ├─ 🔥 [CORE] resonant_kuramoto_detuning_to_dissipation  ➔ Outbound to: Axioms.Trajectory, Axioms.UbiquitousResonance
│  ├─ 🔥 [CORE] tubular_gauge_attractor_of_contraction  ➔ Outbound to: Axioms.AttractorSet, Axioms.PhaseState, Axioms.Trajectory
│  ├─ 🔥 [CORE] pmad_flow_converges_to_attractor  ➔ Outbound to: Axioms.AttractorSet, Axioms.PhaseState, Axioms.Trajectory
│  ├─ 🔥 [CORE] pmad_flow_attractor_and_clv_splitting  ➔ Outbound to: Axioms.AttractorSet, Axioms.PhaseState, Axioms.Trajectory
│  ├─ 🔥 [CORE] uniform_kuramoto_converges_to_attractor  ➔ Outbound to: Axioms.AttractorSet, Axioms.PhaseState, Axioms.UbiquitousResonance
│  ├─ 🔥 [CORE] resonant_kuramoto_converges_to_attractor  ➔ Outbound to: Axioms.AttractorSet, Axioms.PhaseState, Axioms.UbiquitousResonance
│  ├─ 🔥 [CORE] kuramoto_strong_coupling_limit_to_pmad_attractor  ➔ Outbound to: Axioms.AttractorSet, Axioms.PhaseState, Axioms.Trajectory, Axioms.UbiquitousResonance
│  ├─ 🔥 [CORE] global_phase_gauge_invariance   ➔ Outbound to: Axioms.Trajectory
│  ├─ ⬜ [TRIV] stability_under_bounded_perturbations 
│  ├─ 🔥 [CORE] eventually_sign_preserved_of_tendsto  ➔ Outbound to: Vorticity.mutation
│  ├─ 🔥 [CORE] cell_mutation_scale_bounds      ➔ Outbound to: Vorticity.mutation
│  ├─ 🔥 [CORE] laurent_shielded_mutation_invariant  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] cluster_flow_converges_to_attractor  ➔ Outbound to: Axioms.AttractorSet, Axioms.PhaseState, Axioms.Trajectory
└──────────────────────────────────────────────────────────────────────┘
```
</details>

```text
       │
       ▼ [Cross-Module Dependency Pipeline]
```
### 📦 Probability.lean (Born Rule & Bounds)
<details open>
<summary><b>View Module Elements (23 items)</b></summary>

```text
┌─── [Probability.lean] ──────────────────────────────────────────────────┐
│  ├─ ⚙️ [DEF]  PhaseOrderParameter             ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  PhaseOverlapFunctional          ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow
│  ├─ ⚙️ [DEF]  PhaseSpaceContractionRate       ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  MacroscopicBornProbability      ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow
│  ├─ ⚙️ [DEF]  AmplitudeWeight                
│  ├─ ⚙️ [DEF]  TimeSeriesSample               
│  ├─ ⚙️ [DEF]  IsInArnoldTongue                ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow
│  ├─ ⚙️ [DEF]  ResonantPhaseRegime             ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow
│  ├─ 🔥 [CORE] phase_order_parameter_bounds_constructive  ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow
│  ├─ 🔥 [CORE] overlap_limit_of_matched_noiseless_flow  ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow
│  ├─ 🔥 [CORE] uncoupled_flow_volume_conservation  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] born_rule_resonance_limit       ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow
│  ├─ 🔥 [CORE] born_rule_derived_from_paper_dynamics  ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow
│  ├─ 🔥 [CORE] born_rule_general_weighted_limit  ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow
│  ├─ 🔥 [CORE] born_rule_bounded_noise_concentration  ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow
│  ├─ 🔥 [CORE] derive_ftc_evolution            ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow
│  ├─ 🔥 [CORE] pmad_flow_noise_diff_bound      ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow
│  ├─ 🔥 [CORE] pmad_flow_overlap_intervalIntegrable  ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow
│  ├─ 🔥 [CORE] born_rule_noise_degradation_bound_derive_ftc_evolution  ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow, Dynamics.kuramoto_gauge_orbit_forward_invariant, Dynamics.pmad_flow_converges_to_attractor
│  ├─ 🔥 [CORE] born_rule_off_diagonal_coupling_drift_bound  ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow
│  ├─ 🔥 [CORE] born_rule_noise_degradation_of_regime  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] data_pipeline_discretization_bound  ➔ Outbound to: Dynamics.IsPmadFlow
│  ├─ 🔥 [CORE] pmad_trajectory_discretization_bridge  ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow
└──────────────────────────────────────────────────────────────────────┘
```
</details>

```text
       │
       ▼ [Cross-Module Dependency Pipeline]
```
### 📦 Metrics.lean (Compliance Geometry)
<details open>
<summary><b>View Module Elements (32 items)</b></summary>

```text
┌─── [Metrics.lean] ──────────────────────────────────────────────────┐
│  ├─ ⚙️ [DEF]  AttractorDimensionality        
│  ├─ ⚙️ [DEF]  PhaseMomentum                  
│  ├─ ⚙️ [DEF]  EmergentComplianceMetric       
│  ├─ ⚙️ [DEF]  LocalPhaseVelocityGradient      ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  LocalPhaseVorticityTensor       ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  ComplianceFloor                
│  ├─ ⚙️ [DEF]  phaseInnerProduct              
│  ├─ ⚙️ [DEF]  phaseNorm                       ➔ Outbound to: Dynamics.CovariantTangentSplitting
│  ├─ ⚙️ [DEF]  SubspaceHyperAngle              ➔ Outbound to: Axioms.Trajectory, Dynamics.CovariantTangentSplitting
│  ├─ ⚙️ [DEF]  CLVComplianceFloor              ➔ Outbound to: Axioms.Trajectory, Dynamics.CovariantTangentSplitting
│  ├─ ⚙️ [DEF]  NormalizedMetricTraceDensity   
│  ├─ ⚙️ [DEF]  DynamicSpatialAdjacency        
│  ├─ ⚙️ [DEF]  ClusterTranscendenceDegree     
│  ├─ 🔥 [CORE] resonance_monotonicity          ➔ Outbound to: Axioms.UbiquitousResonance
│  ├─ ⬜ [TRIV] spatial_locality_collapse      
│  ├─ ⬜ [TRIV] metric_singularity_censorship  
│  ├─ 🔥 [CORE] stiffness_from_overlap_functional  ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow, Probability.PhaseOverlapFunctional
│  ├─ ⬜ [TRIV] compliance_metric_diagonal_bound 
│  ├─ 🔥 [CORE] vorticity_tensor_magnitude_bound  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] vorticity_tensor_translational_invariance  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] vorticity_tensor_gauge_invariance  ➔ Outbound to: Axioms.Trajectory
│  ├─ ⬜ [TRIV] compliance_floor_monotonicity  
│  ├─ ⬜ [TRIV] compliance_floor_divergence_bounds 
│  ├─ 🔥 [CORE] uniform_kuramoto_clv_orthogonal_compliance  ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow, Dynamics.uniform_kuramoto_tangent_splitting
│  ├─ 🔥 [CORE] clv_compliance_floor_pos        ➔ Outbound to: Axioms.Trajectory, Dynamics.CovariantTangentSplitting, Dynamics.TimeAveragedStiffnessMatrix
│  ├─ 🔥 [CORE] clv_regularized_stiffness_diagonal_bound  ➔ Outbound to: Axioms.Trajectory, Dynamics.CovariantTangentSplitting, Dynamics.IsPmadFlow, Dynamics.sheared_kuramoto_tangent_splitting, Dynamics.shearedTrajectory, Dynamics.TimeAveragedStiffnessMatrix
│  ├─ 🔥 [CORE] sheared_clv_compliance_floor_pos  ➔ Outbound to: Dynamics.sheared_kuramoto_tangent_splitting, Dynamics.shearedStableVec, Dynamics.shearedUnstableVec
│  ├─ 🔥 [CORE] coordinate_independence         ➔ Outbound to: Axioms.Trajectory
│  ├─ ⬜ [TRIV] compliance_metric_positivity   
│  ├─ ⬜ [TRIV] attractor_dimensionality_bounds 
│  ├─ ⬜ [TRIV] attractor_dimensionality_le_trans_degree 
│  ├─ ⬜ [TRIV] thermodynamic_density_regularity_bound 
└──────────────────────────────────────────────────────────────────────┘
```
</details>

```text
       │
       ▼ [Cross-Module Dependency Pipeline]
```
### 📦 Renormalization.lean (Scale Decay)
<details open>
<summary><b>View Module Elements (13 items)</b></summary>

```text
┌─── [Renormalization.lean] ──────────────────────────────────────────────────┐
│  ├─ ⚙️ [DEF]  AttractorDimensionalityRGFlow  
│  ├─ ⚙️ [DEF]  ContinuousAttractorDimensionality 
│  ├─ ⚙️ [DEF]  ContinuousAttractorDimensionalityRGFlow 
│  ├─ ⬜ [TRIV] rg_flow_monotonicity           
│  ├─ 🔥 [CORE] rg_flow_ir_fixed_point          ➔ Outbound to: Metrics.AttractorDimensionality
│  ├─ 🔥 [CORE] compliance_floor_bounds_rg_spectrum  ➔ Outbound to: Metrics.AttractorDimensionality, Metrics.EmergentComplianceMetric, Metrics.metric_singularity_censorship
│  ├─ 🔥 [CORE] dynamics_to_renormalization_capacity_bound  ➔ Outbound to: Dynamics.IsAdmissibleAttractor, Metrics.AttractorDimensionality
│  ├─ 🔥 [CORE] rg_flow_finite_monotonicity     ➔ Outbound to: Metrics.AttractorDimensionality
│  ├─ 🔥 [CORE] rg_flow_uv_bounds               ➔ Outbound to: Metrics.AttractorDimensionality
│  ├─ ⬜ [TRIV] rg_flow_component_bounds       
│  ├─ 🔥 [CORE] rg_flow_c_theorem_analog        ➔ Outbound to: Metrics.AttractorDimensionality
│  ├─ ⬜ [TRIV] continuous_rg_flow_monotonicity 
│  ├─ ⬜ [TRIV] continuous_rg_flow_finite_monotonicity 
└──────────────────────────────────────────────────────────────────────┘
```
</details>

```text
       │
       ▼ [Cross-Module Dependency Pipeline]
```
### 📦 Vorticity.lean (Spacetime Synthesis)
<details open>
<summary><b>View Module Elements (118 items)</b></summary>

```text
┌─── [Vorticity.lean] ──────────────────────────────────────────────────┐
│  ├─ ⚙️ [DEF]  MacroscopicPhaseCurrent        
│  ├─ ⚙️ [DEF]  PhaseVelocityGradient           ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  PhaseVorticityTensor            ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  UnifiedMacroscopicSpacetimeMetricDim 
│  ├─ ⚙️ [DEF]  ColoredKerrNewmanMetricDim     
│  ├─ ⚙️ [DEF]  LocalFrameDraggingVector        ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  FrameDraggingMetricComponent   
│  ├─ ⚙️ [DEF]  UnifiedMacroscopicSpacetimeMetric 
│  ├─ ⚙️ [DEF]  SynthesizedSpacetimeMetric1     ➔ Outbound to: Axioms.Trajectory, Dynamics.ClusterSeed, Dynamics.PhaseSpaceOccupationDensity, Metrics.AttractorDimensionality, Probability.PhaseOrderParameter
│  ├─ ⚙️ [DEF]  SynthesizedSpacetimeMetricDim   ➔ Outbound to: Axioms.Trajectory, Dynamics.PhaseSpaceOccupationDensity, Metrics.AttractorDimensionality, Metrics.CLVComplianceFloor, Metrics.SubspaceHyperAngle, Probability.PhaseOrderParameter
│  ├─ ⚙️ [DEF]  SynthesizedSpacetimeMetricDimCLV  ➔ Outbound to: Axioms.Trajectory, Dynamics.CovariantTangentSplitting, Dynamics.PhaseSpaceOccupationDensity, Metrics.AttractorDimensionality, Metrics.CLVComplianceFloor, Probability.PhaseOrderParameter
│  ├─ ⚙️ [DEF]  TransportArrow                 
│  ├─ ⚙️ [DEF]  PureMicroscaleMetric            ➔ Outbound to: Axioms.Trajectory, Dynamics.ClusterSeed
│  ├─ ⚙️ [DEF]  mutate_seed_seq                 ➔ Outbound to: Dynamics.ClusterSeed, Dynamics.mutate_seed
│  ├─ ⚙️ [DEF]  mutate_matrix_real             
│  ├─ ⚙️ [DEF]  mutate_matrix_real_seq         
│  ├─ ⚙️ [DEF]  sgnReal                        
│  ├─ ⚙️ [DEF]  mutate_c_matrix_real           
│  ├─ ⚙️ [DEF]  mutate_c_matrix_real_seq       
│  ├─ ⚙️ [DEF]  extendBC                       
│  ├─ ⚙️ [DEF]  mutate_g_matrix_real           
│  ├─ ⚙️ [DEF]  mutate_joint_pattern_real_seq  
│  ├─ ⚙️ [DEF]  VarietyChart                   
│  ├─ ⚙️ [DEF]  evaluate_chart_path            
│  ├─ ⚙️ [DEF]  physicalChartFamily            
│  ├─ ⚙️ [DEF]  RealMutationEquivalent          ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  RecurrentGIntersection          ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  AsymptoticGIntersection        
│  ├─ ⚙️ [DEF]  variety_invariant              
│  ├─ ⚙️ [DEF]  NoisyCensorshipRegime           ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow, Dynamics.PhaseSpaceOccupationDensity, Probability.IsInArnoldTongue, Probability.PhaseOrderParameter, Probability.PhaseOverlapFunctional
│  ├─ ⚙️ [DEF]  OverlapVorticityTensor          ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow, Probability.PhaseOverlapFunctional
│  ├─ 🔥 [CORE] vorticity_tensor_antisymmetric  ➔ Outbound to: Axioms.Trajectory
│  ├─ ⬜ [TRIV] compliance_floor_prevents_spacetime_singularity 
│  ├─ 🔥 [CORE] pmad_unification_censorship     ➔ Outbound to: Axioms.Trajectory, Dynamics.ClusterSeed, Dynamics.IsAdmissibleAttractor, Dynamics.PhaseSpaceOccupationDensity, Probability.PhaseOrderParameter
│  ├─ 🔥 [CORE] phase_space_occupation_density_sum_bound  ➔ Outbound to: Axioms.Trajectory, Dynamics.PhaseFlowDerivative, Dynamics.PhaseSpaceOccupationDensity, Metrics.clv_compliance_floor_pos, Metrics.CLVComplianceFloor
│  ├─ 🔥 [CORE] pmad_clv_core_collapse_censorship  ➔ Outbound to: Axioms.Trajectory, Dynamics.CovariantTangentSplitting, Metrics.clv_compliance_floor_pos, Metrics.CLVComplianceFloor, Metrics.SubspaceHyperAngle
│  ├─ 🔥 [CORE] pmad_unification_censorship_dim_clv_alltime  ➔ Outbound to: Axioms.Trajectory, Dynamics.CovariantTangentSplitting, Metrics.clv_compliance_floor_pos, Metrics.CLVComplianceFloor, Metrics.SubspaceHyperAngle
│  ├─ ⬜ [TRIV] matrix_grid_double_sum_bound   
│  ├─ ⬜ [TRIV] complex_norm_from_real_bound   
│  ├─ 🔥 [CORE] phase_overlap_locked_time_collapse  ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow, Probability.born_rule_noise_degradation_bound_derive_ftc_evolution, Probability.PhaseOverlapFunctional
│  ├─ 🔥 [CORE] complex_norm_error_bound_single_slot  ➔ Outbound to: Axioms.Trajectory, Probability.AmplitudeWeight, Probability.born_rule_noise_degradation_of_regime, Probability.PhaseOverlapFunctional, Probability.ResonantPhaseRegime
│  ├─ 🔥 [CORE] complex_norm_error_bound_matrix_grid  ➔ Outbound to: Axioms.Trajectory, Probability.AmplitudeWeight, Probability.PhaseOverlapFunctional, Probability.ResonantPhaseRegime
│  ├─ 🔥 [CORE] derive_order_parameter_handshake_from_dynamics  ➔ Outbound to: Axioms.Trajectory, Dynamics.PhaseSpaceOccupationDensity, Probability.AmplitudeWeight, Probability.PhaseOrderParameter, Probability.PhaseOverlapFunctional, Probability.ResonantPhaseRegime
│  ├─ 🔥 [CORE] pmad_micro_censorship_alltime   ➔ Outbound to: Axioms.Trajectory, Dynamics.PhaseSpaceOccupationDensity, Probability.AmplitudeWeight, Probability.PhaseOrderParameter, Probability.PhaseOverlapFunctional, Probability.ResonantPhaseRegime
│  ├─ 🔥 [CORE] pmad_micro_censorship_of_regime  ➔ Outbound to: Axioms.Trajectory, Dynamics.IsAdmissibleAttractor, Dynamics.PhaseSpaceOccupationDensity, Metrics.AttractorDimensionality, Probability.PhaseOrderParameter, Renormalization.dynamics_to_renormalization_capacity_bound, Renormalization.rg_flow_finite_monotonicity
│  ├─ ⚙️ [DEF]  MicroscaleStiffnessOp           ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  MicroscaleVorticityOp           ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  QuadraticVorticityTransport     ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  CoordinateFreeComplianceOp      ➔ Outbound to: Axioms.Trajectory, Dynamics.CovariantTangentSplitting, Metrics.CLVComplianceFloor
│  ├─ 🔥 [CORE] microscaleVorticityOp_transpose  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] quadraticVorticityTransport_eq_transpose_mul  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] microscaleStiffnessOp_isSymm    ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] complianceOp_posDef             ➔ Outbound to: Axioms.Trajectory, Dynamics.CovariantTangentSplitting, Metrics.clv_compliance_floor_pos, Metrics.CLVComplianceFloor, Metrics.SubspaceHyperAngle
│  ├─ ⚙️ [DEF]  EmergentCoordinateMetricData   
│  ├─ ⚙️ [DEF]  buildEmergentCoordinateMetricData  ➔ Outbound to: Axioms.Trajectory, Dynamics.CovariantTangentSplitting, Metrics.SubspaceHyperAngle
│  ├─ 🔥 [CORE] emergentCoordinateMetric_entrywise_bound  ➔ Outbound to: Axioms.Trajectory, Dynamics.CovariantTangentSplitting, Dynamics.IsAdmissibleAttractor, Metrics.clv_compliance_floor_pos, Metrics.CLVComplianceFloor, Metrics.SubspaceHyperAngle
│  ├─ 🔥 [CORE] pmad_micro_censorship_clv_noisy  ➔ Outbound to: Axioms.Trajectory, Dynamics.CovariantTangentSplitting, Dynamics.IsAdmissibleAttractor, Metrics.AttractorDimensionality, Metrics.clv_compliance_floor_pos, Metrics.CLVComplianceFloor, Metrics.SubspaceHyperAngle
│  ├─ ⬜ [TRIV] macroscopic_geodesic_completeness_invariant 
│  ├─ ⬜ [TRIV] eventually_sign_preserved_of_tendsto 
│  ├─ ⬜ [TRIV] eventually_neg_sign_preserved_of_tendsto 
│  ├─ 🔥 [CORE] vorticity_tensor_limit_bridges_cluster_seed  ➔ Outbound to: Axioms.Trajectory, Dynamics.ClusterSeed
│  ├─ 🔥 [CORE] total_vorticity_sum_zero        ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  HarmonicElectroVorticityField   ➔ Outbound to: Axioms.Trajectory, Dynamics.PhaseSpaceOccupationDensity
│  ├─ 🔥 [CORE] vorticity_harmonic_and_gauss_flux_uniqueness  ➔ Outbound to: Axioms.Trajectory, Dynamics.PhaseSpaceOccupationDensity
│  ├─ 🔥 [CORE] vorticity_to_cluster_sign_bridge  ➔ Outbound to: Axioms.Trajectory, Dynamics.ClusterSeed, Dynamics.IsPmadFlow, Probability.PhaseOverlapFunctional
│  ├─ 🔥 [CORE] derived_vorticity_to_cluster_bridge  ➔ Outbound to: Axioms.Trajectory, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Probability.born_rule_noise_degradation_of_regime, Probability.MacroscopicBornProbability, Probability.ResonantPhaseRegime
│  ├─ 🔥 [CORE] derived_vorticity_to_cluster_sign_bridge  ➔ Outbound to: Axioms.Trajectory, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Probability.MacroscopicBornProbability, Probability.ResonantPhaseRegime
│  ├─ 🔥 [CORE] pmad_uniform_positive_channel_implies_seed_positive  ➔ Outbound to: Axioms.Trajectory, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Probability.MacroscopicBornProbability, Probability.ResonantPhaseRegime
│  ├─ 🔥 [CORE] pmad_realizes_local_acyclic_channel  ➔ Outbound to: Axioms.Trajectory, Dynamics.ClusterSeed, Dynamics.IsLocallyAcyclicAt, Probability.AmplitudeWeight, Probability.MacroscopicBornProbability, Probability.ResonantPhaseRegime
│  ├─ 🔥 [CORE] pmad_realizes_mutation_scale_bound  ➔ Outbound to: Axioms.Trajectory, Dynamics.cell_mutation_scale_bounds, Dynamics.ClusterSeed, Dynamics.IsLocallyAcyclicAt, Dynamics.mutate_seed, Probability.AmplitudeWeight, Probability.MacroscopicBornProbability, Probability.ResonantPhaseRegime
│  ├─ 🔥 [CORE] mutate_seed_of_positive_positive  ➔ Outbound to: Dynamics.ClusterSeed, Dynamics.mutate_seed
│  ├─ 🔥 [CORE] pmad_realizes_mutation_increment  ➔ Outbound to: Axioms.Trajectory, Dynamics.ClusterSeed, Dynamics.IsLocallyAcyclicAt, Dynamics.mutate_seed, Probability.AmplitudeWeight, Probability.MacroscopicBornProbability, Probability.ResonantPhaseRegime
│  ├─ ⬜ [TRIV] tendsto_mutate_matrix_real     
│  ├─ 🔥 [CORE] tendsto_mutate_matrix_real_seq  ➔ Outbound to: Dynamics.ClusterSeed
│  ├─ 🔥 [CORE] mutate_matrix_real_seq_cast     ➔ Outbound to: Dynamics.ClusterSeed, Dynamics.mutate_seed
│  ├─ 🔥 [CORE] mutation_seq_limit_transport    ➔ Outbound to: Dynamics.ClusterSeed
│  ├─ 🔥 [CORE] eventual_sign_along_path        ➔ Outbound to: Dynamics.ClusterSeed
│  ├─ 🔥 [CORE] pmad_realizes_eventual_sign_along_path  ➔ Outbound to: Axioms.Trajectory, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Probability.MacroscopicBornProbability, Probability.ResonantPhaseRegime
│  ├─ ⬜ [TRIV] tendsto_mutate_c_matrix_real   
│  ├─ ⬜ [TRIV] tendsto_mutate_c_matrix_real_seq 
│  ├─ ⬜ [TRIV] pmad_c_vector_sign_coherence_obstruction 
│  ├─ ⬜ [TRIV] extended_mutation_seq_limit_transport 
│  ├─ ⬜ [TRIV] tendsto_mutate_g_matrix_real   
│  ├─ ⬜ [TRIV] extended_g_matrix_seq_limit_transport_helper 
│  ├─ ⬜ [TRIV] extended_g_matrix_seq_limit_transport 
│  ├─ 🔥 [CORE] pmad_drives_extended_g_matrix_transport  ➔ Outbound to: Axioms.Trajectory, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Probability.MacroscopicBornProbability, Probability.ResonantPhaseRegime
│  ├─ ⬜ [TRIV] evaluate_chart_path_eq_mutate_joint_seq 
│  ├─ 🔥 [CORE] pmad_realizes_exchange_graph_morphism  ➔ Outbound to: Axioms.Trajectory, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Probability.MacroscopicBornProbability, Probability.ResonantPhaseRegime
│  ├─ ⬜ [TRIV] evaluate_chart_path_generalized 
│  ├─ ⬜ [TRIV] quasienergy_sideband_invariance_under_mutation 
│  ├─ 🔥 [CORE] pmad_morphism_respects_path_concatenation  ➔ Outbound to: Axioms.Trajectory, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Probability.MacroscopicBornProbability, Probability.ResonantPhaseRegime
│  ├─ ⬜ [TRIV] macro_current_invariant_under_mutation 
│  ├─ 🔥 [CORE] mutation_attractor_recurrent_intersection  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] single_step_g_vector_seed_identifiability  ➔ Outbound to: Axioms.Trajectory
│  ├─ ⬜ [TRIV] mutate_matrix_real_involutive  
│  ├─ ⬜ [TRIV] mutate_matrix_real_skew        
│  ├─ ⬜ [TRIV] mutate_matrix_real_seq_skew    
│  ├─ ⬜ [TRIV] mutate_matrix_real_seq_append  
│  ├─ ⚙️ [DEF]  mutation                       
│  ├─ ⬜ [TRIV] realMutationEquivalent_iff_exists_path 
│  ├─ ⚙️ [DEF]  det2Invariant                  
│  ├─ ⬜ [TRIV] det2Invariant_mutate_step      
│  ├─ ⬜ [TRIV] det2Invariant_mutation_invariant 
│  ├─ ⚙️ [DEF]  markovInvariant3               
│  ├─ ⚙️ [DEF]  InCyclicMarkovChamber3         
│  ├─ ⬜ [TRIV] markovInvariant3_step_and_chamber 
│  ├─ ⬜ [TRIV] markovInvariant3_mutation_invariant 
│  ├─ ⚙️ [DEF]  MutationOrbitSet               
│  ├─ ⬜ [TRIV] realMutationEquivalent_iff_orbit_set_eq 
│  ├─ ⚙️ [DEF]  restrictSubquiver3             
│  ├─ ⚙️ [DEF]  IsIsolatedSubquiver3           
│  ├─ ⬜ [TRIV] markovInvariant3_isolated_subquiver_arbitrary_rank 
│  ├─ ⚙️ [DEF]  IsSinkOrSource                 
│  ├─ ⬜ [TRIV] mutate_matrix_real_of_sink_or_source 
│  ├─ ⬜ [TRIV] realMutationEquivalent_neg_of_bipartite 
│  ├─ ⬜ [TRIV] variety_invariant_is_mutation_invariant 
│  ├─ ⬜ [TRIV] variety_invariant_separates_mutation_classes 
│  ├─ ⬜ [TRIV] cluster_seed_non_equivalence_certificate 
└──────────────────────────────────────────────────────────────────────┘
```
</details>

```text
       │
       ▼ [Cross-Module Dependency Pipeline]
```
### 📦 Incompleteness.lean (Decoupled Limits)
<details open>
<summary><b>View Module Elements (11 items)</b></summary>

```text
┌─── [Incompleteness.lean] ──────────────────────────────────────────────────┐
│  ├─ ⚙️ [DEF]  FullPhaseSpace                 
│  ├─ ⚙️ [DEF]  EmergentEffectiveForce         
│  ├─ ⚙️ [DEF]  VisibleSubmanifoldEvolution    
│  ├─ ⚙️ [DEF]  EmergentClusterForce            ➔ Outbound to: Dynamics.ClusterSeed
│  ├─ ⚙️ [DEF]  SeedEmergentMetric              ➔ Outbound to: Dynamics.ClusterSeed
│  ├─ 🔥 [CORE] visible_submanifold_decoupling_limit  ➔ Outbound to: Metrics.resonance_monotonicity
│  ├─ 🔥 [CORE] resonance_modulation_of_manifold_evolution  ➔ Outbound to: Axioms.UbiquitousResonance, Metrics.DynamicSpatialAdjacency, Metrics.resonance_monotonicity, Vorticity.mutation
│  ├─ 🔥 [CORE] hidden_sector_backaction_invariant  ➔ Outbound to: Axioms.AttractorSet, Axioms.IsDynamicallyStable, Axioms.PhaseState, Axioms.Trajectory, Dynamics.ClusterSeed, Dynamics.mutate_seed
│  ├─ 🔥 [CORE] mutation_preserves_metric_regularity  ➔ Outbound to: Dynamics.ClusterSeed, Dynamics.mutate_seed
│  ├─ 🔥 [CORE] attractor_trajectory_to_metric_link  ➔ Outbound to: Axioms.AttractorSet, Axioms.IsDynamicallyStable, Axioms.PhaseState, Axioms.Trajectory, Dynamics.ClusterSeed, Dynamics.IsPmadFlow, Probability.AmplitudeWeight, Probability.born_rule_noise_degradation_of_regime, Probability.MacroscopicBornProbability, Probability.ResonantPhaseRegime
│  ├─ 🔥 [CORE] closed_loop_metric_backaction_fixed_point  ➔ Outbound to: Axioms.AttractorSet, Axioms.PhaseState, Axioms.Trajectory, Dynamics.cluster_flow_converges_to_attractor, Dynamics.ClusterSeed, Dynamics.IsClassOneStable, Dynamics.IsLaurentShielded, Dynamics.IsPmadFlow, Probability.AmplitudeWeight, Probability.born_rule_noise_degradation_of_regime, Probability.ResonantPhaseRegime
└──────────────────────────────────────────────────────────────────────┘
```
</details>

```text
       │
       ▼ [Cross-Module Dependency Pipeline]
```
### 📦 Spectrum.lean (Resonance Scan & Cross-Dim Overlap)
<details open>
<summary><b>View Module Elements (17 items)</b></summary>

```text
┌─── [Spectrum.lean] ──────────────────────────────────────────────────┐
│  ├─ ⚙️ [DEF]  SpectralScanConfig             
│  ├─ ⚙️ [DEF]  SpectralScanConfig.            
│  ├─ ⚙️ [DEF]  SpectralScanConfig.freqAt      
│  ├─ ⚙️ [DEF]  IsResonanceHit                 
│  ├─ ⚙️ [DEF]  resonanceScan                  
│  ├─ ⚙️ [DEF]  normalizedModeOverlap           ➔ Outbound to: Metrics.phaseInnerProduct, Metrics.phaseNorm
│  ├─ ⚙️ [DEF]  HasCrossDimensionalOverlap     
│  ├─ ⬜ [TRIV] resonanceScan_mem_spec         
│  ├─ 🔥 [CORE] effective_dimension_ir_settling  ➔ Outbound to: Metrics.AttractorDimensionality, Renormalization.rg_flow_c_theorem_analog
│  ├─ 🔥 [CORE] effective_dimension_capacity_bounds  ➔ Outbound to: Metrics.attractor_dimensionality_bounds, Metrics.AttractorDimensionality
│  ├─ 🔥 [CORE] no_resonances_above_cutoff      ➔ Outbound to: Metrics.CLVComplianceFloor, Metrics.EmergentComplianceMetric
│  ├─ 🔥 [CORE] dynamic_stiffness_compliance_bound  ➔ Outbound to: Metrics.compliance_metric_diagonal_bound, Metrics.EmergentComplianceMetric
│  ├─ 🔥 [CORE] normalizedModeOverlap_comm      ➔ Outbound to: Metrics.phaseInnerProduct, Metrics.phaseNorm
│  ├─ 🔥 [CORE] normalizedModeOverlap_nonneg    ➔ Outbound to: Metrics.phaseInnerProduct
│  ├─ 🔥 [CORE] orthogonal_modes_decouple       ➔ Outbound to: Axioms.UbiquitousResonance, Metrics.phaseInnerProduct
│  ├─ 🔥 [CORE] cross_dimensional_resonance_modulation  ➔ Outbound to: Axioms.UbiquitousResonance, Incompleteness.EmergentEffectiveForce, Incompleteness.resonance_modulation_of_manifold_evolution, Incompleteness.VisibleSubmanifoldEvolution, Metrics.DynamicSpatialAdjacency
│  ├─ 🔥 [CORE] visible_sector_spectral_decoupling  ➔ Outbound to: Incompleteness.EmergentEffectiveForce, Incompleteness.visible_submanifold_decoupling_limit, Incompleteness.VisibleSubmanifoldEvolution
└──────────────────────────────────────────────────────────────────────┘
```
</details>

```text
       │
       ▼ [Cross-Module Dependency Pipeline]
```
### 📦 Test.lean (spiral-vm runtime example)
<details open>
<summary><b>View Module Elements (16 items)</b></summary>

```text
┌─── [Test.lean] ──────────────────────────────────────────────────┐
│  ├─ ⚙️ [DEF]  SpiralAlgoConfig               
│  ├─ ⚙️ [DEF]  executionStepCount             
│  ├─ ⚙️ [DEF]  IsSubExponentiallyBounded      
│  ├─ ⚙️ [DEF]  CoprimeInitialState            
│  ├─ ⚙️ [DEF]  PhaseGradientStep              
│  ├─ ⚙️ [DEF]  DualToneWaveform               
│  ├─ ⚙️ [DEF]  MeanFieldState                 
│  ├─ ⚙️ [DEF]  SpiralLatticeRegime             ➔ Outbound to: Metrics.AttractorDimensionality
│  ├─ ⬜ [TRIV] executionStepCount_polynomial  
│  ├─ ⬜ [TRIV] spiral_shor_like_subexponential_bound 
│  ├─ 🔥 [CORE] pmad_rg_attractor_convergence_time  ➔ Outbound to: Axioms.Trajectory, Dynamics.IsAdmissibleAttractor, Dynamics.IsPmadFlow, Dynamics.pmad_flow_converges_to_attractor, Metrics.AttractorDimensionality, Renormalization.dynamics_to_renormalization_capacity_bound, Renormalization.rg_flow_c_theorem_analog
│  ├─ 🔥 [CORE] gradient_descent_runtime_linearity  ➔ Outbound to: Metrics.AttractorDimensionality, Renormalization.rg_flow_c_theorem_analog
│  ├─ 🔥 [CORE] dual_tone_attractor_smoothing   ➔ Outbound to: Metrics.AttractorDimensionality, Renormalization.rg_flow_c_theorem_analog
│  ├─ ⬜ [TRIV] mean_field_velocity_bounded    
│  ├─ ⬜ [TRIV] global_non_linear_lattice_convergence 
│  ├─ 🔥 [CORE] stochastic_gradient_linearity   ➔ Outbound to: Axioms.Trajectory, Probability.AmplitudeWeight, Probability.born_rule_noise_degradation_of_regime, Probability.MacroscopicBornProbability, Probability.pmad_trajectory_discretization_bridge, Probability.ResonantPhaseRegime, Probability.TimeSeriesSample
└──────────────────────────────────────────────────────────────────────┘
```
</details>

```text
       │
       ▼ [Cross-Module Dependency Pipeline]
```
### 📦 PhyslibBridge.lean (Show equivalence with Physlib)
<details open>
<summary><b>View Module Elements (156 items)</b></summary>

```text
┌─── [PhyslibBridge.lean] ──────────────────────────────────────────────────┐
│  ├─ ⚙️ [DEF]  K0                             
│  ├─ ⚙️ [DEF]  K1                             
│  ├─ ⚙️ [DEF]  bundledPmadPhaseDampingChannel 
│  ├─ ⚙️ [DEF]  nodalFlux                       ➔ Outbound to: Axioms.Trajectory, Vorticity.PhaseVorticityTensor
│  ├─ ⚙️ [DEF]  posSector                       ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  simplexFrustration              ➔ Outbound to: Spectrum.resonanceScan
│  ├─ ⚙️ [DEF]  RealizedBySpectralScan          ➔ Outbound to: Spectrum.resonanceScan, Spectrum.SpectralScanConfig, Vorticity.PhaseVorticityTensor
│  ├─ ⚙️ [DEF]  vorticityUpperChannels4         ➔ Outbound to: Dynamics.TimeAveragedStiffnessMatrix
│  ├─ ⚙️ [DEF]  pmadDynamicStiffness            ➔ Outbound to: Axioms.Trajectory, Dynamics.TimeAveragedStiffnessMatrix, Vorticity.PhaseVorticityTensor
│  ├─ ⚙️ [DEF]  derivedWinding                  ➔ Outbound to: Axioms.Trajectory, Vorticity.PhaseVorticityTensor
│  ├─ ⚙️ [DEF]  activeVorticityChannels         ➔ Outbound to: Axioms.Trajectory, Vorticity.PhaseVorticityTensor
│  ├─ ⚙️ [DEF]  kuramotoWeightedTorque          ➔ Outbound to: Dynamics.IsPmadFlow
│  ├─ ⚙️ [DEF]  IsPmadFlowSubbundlePlateau      ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow
│  ├─ ⬜ [TRIV] kuramotoWeightedTorque_bound_of_plateau 
│  ├─ ⬜ [TRIV] kuramotoWeightedTorque_taylor5_bound 
│  ├─ ⬜ [TRIV] pmad_flow_subbundle_plateau_derives_linear_balance 
│  ├─ ⬜ [TRIV] pmad_flow_subbundle_plateau_derives_cubic_balance 
│  ├─ ⚙️ [DEF]  weakSector                      ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  ChiralSubbundleProfile         
│  ├─ ⚙️ [DEF]  ChiralSubbundleProfile.multipletWeight 
│  ├─ ⚙️ [DEF]  ChiralSubbundleProfile.colorWeight 
│  ├─ ⚙️ [DEF]  ChiralSubbundleProfile.weakWeight 
│  ├─ ⚙️ [DEF]  inColorCoupling                 ➔ Outbound to: Axioms.Trajectory, Vorticity.PhaseVorticityTensor
│  ├─ ⚙️ [DEF]  inWeakCoupling                  ➔ Outbound to: Axioms.Trajectory, Vorticity.PhaseVorticityTensor
│  ├─ ⚙️ [DEF]  vorticityChiralProfile          ➔ Outbound to: Axioms.Trajectory, Vorticity.PhaseVorticityTensor
│  ├─ ⚙️ [DEF]  ChiralSubbundleProfile.algebraicMixedWeight  ➔ Outbound to: Axioms.Trajectory, Vorticity.PhaseVorticityTensor
│  ├─ ⚙️ [DEF]  demoSpec                        ➔ Outbound to: Vorticity.PhaseVorticityTensor
│  ├─ ⚙️ [DEF]  demoCoupling5                  
│  ├─ ⚙️ [DEF]  demoCoupling4                  
│  ├─ ⚙️ [DEF]  demoChannels                   
│  ├─ ⚙️ [DEF]  demoActiveSet                  
│  ├─ 🔥 [CORE] minimal_simplex_partition_is_three_two  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] posSector_card_eq_three_of_minimal_frustration  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] generation_count_locked_to_three  ➔ Outbound to: Axioms.Trajectory, Vorticity.PhaseVorticityTensor
│  ├─ 🔥 [CORE] phaseVorticityTensor_diag_zero  ➔ Outbound to: Axioms.Trajectory, Vorticity.PhaseVorticityTensor
│  ├─ 🔥 [CORE] phaseVorticityTensor_determined_by_upper4  ➔ Outbound to: Axioms.Trajectory, Vorticity.PhaseVorticityTensor
│  ├─ 🔥 [CORE] activeVorticityChannels_card_bounds  ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow, Vorticity.PhaseVorticityTensor
│  ├─ 🔥 [CORE] weakSector_card_eq_two          ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] vorticityChiralProfile_coordinate_free_perm  ➔ Outbound to: Axioms.Trajectory, Vorticity.PhaseVorticityTensor
│  ├─ ⚙️ [DEF]  FourDimChiralVorticityRegimeCoordFree  ➔ Outbound to: Axioms.Trajectory, Metrics.AttractorDimensionality, Vorticity.PhaseVorticityTensor
│  ├─ ⚙️ [DEF]  FourDimChiralVorticityRegimeCoordFree.k_s  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] FourDimChiralVorticityRegimeCoordFree.hk_bounds  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] vorticity_four_dim_independent_channel_count  ➔ Outbound to: Axioms.Trajectory, Metrics.AttractorDimensionality, Vorticity.PhaseVorticityTensor, Vorticity.vorticity_tensor_antisymmetric
│  ├─ 🔥 [CORE] emergent_chiral_vorticity_and_sm_spectrum  ➔ Outbound to: Axioms.Trajectory, Metrics.AttractorDimensionality, Renormalization.rg_flow_c_theorem_analog, Vorticity.PhaseVorticityTensor
│  ├─ 🔥 [CORE] FourDimChiralVorticityRegimeCoordFree.exists_perm_hypercharges  ➔ Outbound to: Axioms.Trajectory, Vorticity.PhaseVorticityTensor
│  ├─ ⚙️ [DEF]  nodalFluxDim                    ➔ Outbound to: Axioms.Trajectory, Vorticity.PhaseVorticityTensor
│  ├─ ⚙️ [DEF]  posSectorDim                    ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  weakSectorDim                   ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  simplexFrustrationDim          
│  ├─ ⚙️ [DEF]  vorticityUpperChannels         
│  ├─ ⬜ [TRIV] vorticityUpperChannels_card    
│  ├─ ⚙️ [DEF]  activeVorticityChannelsDim      ➔ Outbound to: Axioms.Trajectory, Vorticity.PhaseVorticityTensor
│  ├─ ⚙️ [DEF]  derivedWindingDim               ➔ Outbound to: Axioms.Trajectory, Vorticity.PhaseVorticityTensor
│  ├─ ⚙️ [DEF]  vorticityChiralProfileDim       ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow, Vorticity.PhaseVorticityTensor
│  ├─ ⚙️ [DEF]  IsPmadFlowSubbundlePlateauDim   ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow
│  ├─ ⚙️ [DEF]  ChiralVorticityRegime           ➔ Outbound to: Axioms.Trajectory, Metrics.AttractorDimensionality, Vorticity.PhaseVorticityTensor
│  ├─ ⬜ [TRIV] minimal_simplex_partition_dim3_is_two_two 
│  ├─ 🔥 [CORE] three_dim_chiral_obstruction    ➔ Outbound to: Axioms.Trajectory
│  ├─ ⬜ [TRIV] minimal_simplex_partition_dim12_is_seven_six 
│  ├─ ⚙️ [DEF]  demoSpec12                     
│  ├─ 🔥 [CORE] demoSpec12_ir_dim               ➔ Outbound to: Metrics.AttractorDimensionality
│  ├─ 🔥 [CORE] twelve_dim_attractor_predictions  ➔ Outbound to: Axioms.Trajectory
│  ├─ ⬜ [TRIV] chiral_anomaly_requires_square_discriminant 
│  ├─ ⚙️ [DEF]  minFrustrationColorRank        
│  ├─ ⚙️ [DEF]  minFrustrationWeakRank         
│  ├─ ⚙️ [DEF]  minFrustrationAnomalyDisc      
│  ├─ ⚙️ [DEF]  isSquareBin                    
│  ├─ ⚙️ [DEF]  isSquareNat                    
│  ├─ ⬜ [TRIV] minimal_frustration_chiral_sweep_3_to_60 
│  ├─ ⬜ [TRIV] infinite_even_dim_sm_family    
│  ├─ ⬜ [TRIV] dim21_self_dual_chiral_solution 
│  ├─ ⬜ [TRIV] projected_subbundle_anomaly_inflow 
│  ├─ ⬜ [TRIV] orthogonal_hidden_sector_preserves_visible_anomaly_cancellation 
│  ├─ ⚙️ [DEF]  overlapBulkWeight               ➔ Outbound to: Spectrum.normalizedModeOverlap
│  ├─ 🔥 [CORE] overlap_weighted_anomaly_inflow  ➔ Outbound to: Metrics.phaseInnerProduct, Spectrum.normalizedModeOverlap, Spectrum.normalizedModeOverlap_nonneg
│  ├─ 🔥 [CORE] orthogonal_bulk_modes_zero_inflow  ➔ Outbound to: Metrics.phaseInnerProduct, Spectrum.HasCrossDimensionalOverlap, Spectrum.normalizedModeOverlap, Spectrum.orthogonal_modes_decouple
│  ├─ 🔥 [CORE] demoSpec_ir_dim                 ➔ Outbound to: Metrics.AttractorDimensionality
│  ├─ 🔥 [CORE] demoCoupling5_nodalFlux         ➔ Outbound to: Vorticity.PhaseVelocityGradient, Vorticity.PhaseVorticityTensor
│  ├─ ⬜ [TRIV] demoCoupling5_posSector        
│  ├─ ⬜ [TRIV] demoCoupling5_weakSector       
│  ├─ ⬜ [TRIV] demoCoupling5_col_supp         
│  ├─ 🔥 [CORE] demoCoupling5_weak_supp         ➔ Outbound to: Vorticity.PhaseVelocityGradient, Vorticity.PhaseVorticityTensor
│  ├─ 🔥 [CORE] demoCoupling4_vorticity         ➔ Outbound to: Vorticity.PhaseVelocityGradient, Vorticity.PhaseVorticityTensor
│  ├─ ⬜ [TRIV] demo_active_channels_eq        
│  ├─ ⬜ [TRIV] demo_derived_winding           
│  ├─ 🔥 [CORE] stationary_twist_is_subbundle_plateau2  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] stationary_twist_is_subbundle_plateau4  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] fourDimChiralVorticityRegimeCoordFree_nonempty  ➔ Outbound to: Dynamics.IsPmadFlow, Vorticity.PhaseVorticityTensor
│  ├─ 🔥 [CORE] physlib_quantum_probability_general_bridge  ➔ Outbound to: Axioms.Trajectory, Probability.AmplitudeWeight, Probability.born_rule_noise_degradation_of_regime, Probability.MacroscopicBornProbability, Probability.ResonantPhaseRegime
│  ├─ 🔥 [CORE] amplitude_weight_equals_quantum_norm  ➔ Outbound to: Probability.AmplitudeWeight
│  ├─ 🔥 [CORE] physlib_off_diagonal_decoherence_bound  ➔ Outbound to: Axioms.Trajectory, Probability.AmplitudeWeight, Probability.born_rule_noise_degradation_of_regime, Probability.MacroscopicBornProbability, Probability.pmad_flow_noise_diff_bound, Probability.ResonantPhaseRegime
│  ├─ ⬜ [TRIV] bundled_pmad_channel_evaluation 
│  ├─ 🔥 [CORE] pmad_flow_tracks_bundled_cptp_output  ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow, Dynamics.TimeAveragedStiffnessMatrix, Probability.AmplitudeWeight, Probability.MacroscopicBornProbability, Probability.ResonantPhaseRegime
│  ├─ 🔥 [CORE] timeAveragedStiffness_on_gauge_orbit  ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow, Dynamics.kuramoto_gauge_orbit_forward_invariant, Dynamics.TimeAveragedStiffnessMatrix
│  ├─ 🔥 [CORE] pmadDynamicStiffness_det_of_flow  ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow
│  ├─ ⚙️ [DEF]  toThreeGenSMCharges             ➔ Outbound to: Axioms.Trajectory
│  ├─ ⬜ [TRIV] sm_accs_of_eq_three            
│  ├─ 🔥 [CORE] pmad_flow_spectrum_satisfies_sm_accs_coordinate_free  ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow, Dynamics.TimeAveragedStiffnessMatrix, Metrics.AttractorDimensionality, Spectrum.IsResonanceHit, Spectrum.resonanceScan, Spectrum.SpectralScanConfig, Spectrum.SpectralScanConfig., Spectrum.SpectralScanConfig.freqAt, Vorticity.PhaseVorticityTensor
│  ├─ ⚙️ [DEF]  IsVorticityModeHiggsPlateau     ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow
│  ├─ ⚙️ [DEF]  pmadEmergentHiggsPotential      ➔ Outbound to: Vorticity.MacroscopicPhaseCurrent, Vorticity.PhaseVorticityTensor
│  ├─ 🔥 [CORE] pmad_vorticity_singlet_mode_derives_higgs_potential  ➔ Outbound to: Axioms.Trajectory, Metrics.AttractorDimensionality, Renormalization.rg_flow_c_theorem_analog, Vorticity.MacroscopicPhaseCurrent, Vorticity.PhaseVorticityTensor
│  ├─ 🔥 [CORE] vorticityModeHiggsPlateau_nonempty  ➔ Outbound to: Axioms.Trajectory, Metrics.CLVComplianceFloor, Metrics.phaseInnerProduct, Metrics.phaseNorm, Metrics.SubspaceHyperAngle
│  ├─ 🔥 [CORE] clv_inner_product_and_norm_gauge_reflection_invariant  ➔ Outbound to: Metrics.phaseInnerProduct, Metrics.phaseNorm
│  ├─ 🔥 [CORE] pmad_emergent_z6_stabilizer_of_four_dim_spectrum  ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  lorentzIdxToFin                 ➔ Outbound to: Vorticity.EmergentCoordinateMetricData
│  ├─ ⚙️ [DEF]  toPhyslibCoordinateMetric       ➔ Outbound to: Metrics.CLVComplianceFloor, Vorticity.EmergentCoordinateMetricData
│  ├─ 🔥 [CORE] pmad_flow_emergent_metric_physlib_bridge  ➔ Outbound to: Axioms.Trajectory, Dynamics.CovariantTangentSplitting, Dynamics.IsAdmissibleAttractor, Metrics.CLVComplianceFloor, Metrics.SubspaceHyperAngle, Vorticity.buildEmergentCoordinateMetricData, Vorticity.emergentCoordinateMetric_entrywise_bound, Vorticity.MicroscaleStiffnessOp
│  ├─ 🔥 [CORE] pmad_flow_emergent_metric_vacuum_einstein_and_kretschmann_flat  ➔ Outbound to: Axioms.Trajectory, Dynamics.CovariantTangentSplitting, Metrics.SubspaceHyperAngle, Vorticity.buildEmergentCoordinateMetricData, Vorticity.MicroscaleStiffnessOp
│  ├─ ⚙️ [DEF]  pmadSphericalDiag              
│  ├─ ⚙️ [DEF]  pmadSphericalCoordinateMetric   ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Metrics.CLVComplianceFloor, Vorticity.MicroscaleStiffnessOp
│  ├─ 🔥 [CORE] pmad_emergent_spherical_profile_recovers_upstream_schwarzschild  ➔ Outbound to: Axioms.Trajectory, Dynamics.CovariantTangentSplitting, Metrics.CLVComplianceFloor, Vorticity.HarmonicElectroVorticityField, Vorticity.MicroscaleStiffnessOp, Vorticity.vorticity_harmonic_and_gauss_flux_uniqueness
│  ├─ ⚙️ [DEF]  pmadUpstreamRNChart            
│  ├─ ⬜ [TRIV] pmadUpstreamRNChart_ricciComp_eq_zero 
│  ├─ 🔥 [CORE] pmadUpstreamRNChart_einsteinComp_eq_zero  ➔ Outbound to: Vorticity.HarmonicElectroVorticityField
│  ├─ 🔥 [CORE] radial_spatialLaplacian_zero_derives_charged_harmonic_field  ➔ Outbound to: Axioms.Trajectory, Dynamics.PhaseSpaceOccupationDensity, Vorticity.HarmonicElectroVorticityField
│  ├─ 🔥 [CORE] pmad_emergent_rn_profile_recovers_upstream_rn  ➔ Outbound to: Axioms.Trajectory, Dynamics.CovariantTangentSplitting, Dynamics.PhaseSpaceOccupationDensity, Metrics.CLVComplianceFloor, Vorticity.MicroscaleStiffnessOp, Vorticity.vorticity_harmonic_and_gauss_flux_uniqueness
│  ├─ 🔥 [CORE] pmad_emergent_rnds_profile_recovers_upstream_rnds_and_kretschmann  ➔ Outbound to: Axioms.Trajectory, Dynamics.CovariantTangentSplitting, Dynamics.PhaseSpaceOccupationDensity, Metrics.CLVComplianceFloor, Vorticity.MicroscaleStiffnessOp, Vorticity.vorticity_harmonic_and_gauss_flux_uniqueness
│  ├─ ⚙️ [DEF]  pmadUpstreamSpheroidalRNChart   ➔ Outbound to: Vorticity.HarmonicElectroVorticityField
│  ├─ 🔥 [CORE] pmad_emergent_spheroidal_rn_recovers_upstream_spheroidal  ➔ Outbound to: Axioms.Trajectory, Dynamics.CovariantTangentSplitting, Dynamics.PhaseSpaceOccupationDensity, Metrics.CLVComplianceFloor, Vorticity.MicroscaleStiffnessOp, Vorticity.vorticity_harmonic_and_gauss_flux_uniqueness
│  ├─ ⚙️ [DEF]  pmadIsotropicConformalMetric   
│  ├─ 🔥 [CORE] pmad_isotropic_conformal_preserves_null_cone_and_4d_scalar_curvature  ➔ Outbound to: Axioms.Trajectory, Dynamics.CovariantTangentSplitting, Metrics.CLVComplianceFloor, Vorticity.MicroscaleStiffnessOp
│  ├─ 🔥 [CORE] pmad_weak_field_stiffness_recovers_newtonian_and_tt_plane_wave  ➔ Outbound to: Axioms.Trajectory, Dynamics.CovariantTangentSplitting, Metrics.CLVComplianceFloor, Vorticity.MicroscaleStiffnessOp
│  ├─ ⚙️ [DEF]  chainCoupling                   ➔ Outbound to: Dynamics.KuramotoJacobian
│  ├─ 🔥 [CORE] kuramoto_jacobian_chain_eq_discrete_laplacian  ➔ Outbound to: Axioms.Trajectory, Dynamics.kuramoto_jacobian_on_gauge_orbit, Dynamics.KuramotoJacobian
│  ├─ ⬜ [TRIV] traveling_phase_wave_deriv     
│  ├─ 🔥 [CORE] symmetric_second_diff_tendsto_deriv2  ➔ Outbound to: Dynamics.KuramotoJacobian
│  ├─ 🔥 [CORE] kuramoto_chain_continuum_second_deriv_limit  ➔ Outbound to: Axioms.Trajectory, Dynamics.KuramotoJacobian
│  ├─ ⚙️ [DEF]  cubicLatticeCoupling3D          ➔ Outbound to: Dynamics.KuramotoJacobian
│  ├─ 🔥 [CORE] kuramoto_jacobian_3d_cubic_lattice_eq_discrete_laplacian  ➔ Outbound to: Axioms.Trajectory, Dynamics.kuramoto_jacobian_on_gauge_orbit, Dynamics.KuramotoJacobian
│  ├─ 🔥 [CORE] kuramoto_3d_lattice_continuum_spatialLaplacian_limit  ➔ Outbound to: Axioms.Trajectory, Dynamics.KuramotoJacobian, Vorticity.HarmonicElectroVorticityField
│  ├─ 🔥 [CORE] radial_spatialLaplacian_zero_derives_newtonian_potential  ➔ Outbound to: Axioms.Trajectory, Dynamics.PhaseSpaceOccupationDensity, Vorticity.HarmonicElectroVorticityField, Vorticity.vorticity_harmonic_and_gauss_flux_uniqueness
│  ├─ 🔥 [CORE] pmad_emergent_spherical_laplacian_recovers_upstream_schwarzschild  ➔ Outbound to: Axioms.Trajectory, Dynamics.CovariantTangentSplitting, Dynamics.PhaseSpaceOccupationDensity, Metrics.CLVComplianceFloor, Vorticity.MicroscaleStiffnessOp
│  ├─ ⬜ [TRIV] traveling_phase_wave_solves_minkowskiDalembertian 
│  ├─ 🔥 [CORE] planeWave_hComp_apply           ➔ Outbound to: Dynamics.KuramotoJacobian
│  ├─ 🔥 [CORE] pmad_kuramoto_lattice_derives_tt_gravitational_waves  ➔ Outbound to: Axioms.Trajectory, Dynamics.KuramotoJacobian, Dynamics.PhaseSpaceOccupationDensity
│  ├─ ⚙️ [DEF]  graphLaplacianDensity           ➔ Outbound to: Axioms.Trajectory, Dynamics.PhaseSpaceOccupationDensity
│  ├─ 🔥 [CORE] graphLaplacianDensity_sum_zero  ➔ Outbound to: Axioms.Trajectory, Dynamics.PhaseSpaceOccupationDensity
│  ├─ 🔥 [CORE] pmad_occupation_density_derives_newtonian_poisson  ➔ Outbound to: Axioms.Trajectory, Renormalization.ContinuousAttractorDimensionality
│  ├─ ⚙️ [DEF]  sakharovInducedInverseNewton    ➔ Outbound to: Renormalization.ContinuousAttractorDimensionality
│  ├─ ⚙️ [DEF]  sakharovInducedEinsteinHilbertDensity  ➔ Outbound to: Renormalization.ContinuousAttractorDimensionality
│  ├─ 🔥 [CORE] pmad_sakharov_induced_gravity_from_spectral_action  ➔ Outbound to: Renormalization.continuous_rg_flow_finite_monotonicity, Renormalization.ContinuousAttractorDimensionality
│  ├─ 🔥 [CORE] pmad_traveling_conformal_wave_ricci_scalar_zero  ➔ Outbound to: Axioms.Trajectory, Dynamics.CovariantTangentSplitting, Metrics.CLVComplianceFloor, Vorticity.MicroscaleStiffnessOp
│  ├─ 🔥 [CORE] pmad_unified_emergent_gravity_from_phase_dynamics  ➔ Outbound to: Axioms.Trajectory, Dynamics.CovariantTangentSplitting, Dynamics.KuramotoJacobian, Dynamics.sheared_kuramoto_tangent_splitting, Metrics.CLVComplianceFloor, Renormalization.ContinuousAttractorDimensionality, Vorticity.MicroscaleStiffnessOp
│  ├─ 🔥 [CORE] pmad_unified_emergent_gravity_witness  ➔ Outbound to: Dynamics.sheared_kuramoto_tangent_splitting, Dynamics.shearedCoupling, Dynamics.shearedTrajectory, Metrics.CLVComplianceFloor, Metrics.sheared_clv_compliance_floor_pos, Renormalization.ContinuousAttractorDimensionality, Vorticity.ColoredKerrNewmanMetricDim, Vorticity.MicroscaleStiffnessOp, Vorticity.PhaseVelocityGradient, Vorticity.UnifiedMacroscopicSpacetimeMetricDim
│  ├─ 🔥 [CORE] coloredKerrNewman_colorless_reduction  ➔ Outbound to: Vorticity.ColoredKerrNewmanMetricDim, Vorticity.UnifiedMacroscopicSpacetimeMetricDim
│  ├─ 🔥 [CORE] coloredKerrNewman_abelian_cartan_equivalence  ➔ Outbound to: Vorticity.ColoredKerrNewmanMetricDim, Vorticity.UnifiedMacroscopicSpacetimeMetricDim
│  ├─ 🔥 [CORE] coloredKerrNewman_singularity_censorship  ➔ Outbound to: Vorticity.ColoredKerrNewmanMetricDim, Vorticity.UnifiedMacroscopicSpacetimeMetricDim
│  ├─ 🔥 [CORE] pmad_sm_anomaly_cancellation_constrains_colored_kerr_newman_horizon  ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow, Vorticity.ColoredKerrNewmanMetricDim, Vorticity.UnifiedMacroscopicSpacetimeMetricDim
│  ├─ ⚙️ [DEF]  pmadConstructedHiggsVacuum     
│  ├─ 🔥 [CORE] pmad_emergent_sm_gauge_group_z6_and_unbroken_em_stabilizer  ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  pmadGenerationMassMatrix        ➔ Outbound to: Metrics.phaseInnerProduct
│  ├─ 🔥 [CORE] pmad_three_gen_yukawa_hierarchy_and_five_fermion_reps  ➔ Outbound to: Axioms.AttractorSet, Axioms.Trajectory, Dynamics.resonant_kuramoto_converges_to_attractor, Metrics.CLVComplianceFloor, Metrics.phaseInnerProduct, Metrics.uniform_kuramoto_clv_orthogonal_compliance, Vorticity.PhaseVorticityTensor, Vorticity.total_vorticity_sum_zero
│  ├─ 🔥 [CORE] pmad_kuramoto_attractor_derives_flat_isotropic_flrw  ➔ Outbound to: Axioms.AttractorSet, Axioms.PhaseState, Axioms.Trajectory, Axioms.UbiquitousResonance, Dynamics.CovariantTangentSplitting, Dynamics.IsPmadFlow, Dynamics.resonant_kuramoto_converges_to_attractor, Metrics.CLVComplianceFloor, Metrics.ComplianceFloor, Metrics.SubspaceHyperAngle, Metrics.vorticity_tensor_gauge_invariance, Vorticity.PhaseVorticityTensor, Vorticity.total_vorticity_sum_zero
│  ├─ 🔥 [CORE] pmad_strong_cp_theta_zero_without_axion  ➔ Outbound to: Axioms.Trajectory, Metrics.vorticity_tensor_gauge_invariance, Vorticity.PhaseVorticityTensor, Vorticity.total_vorticity_sum_zero
│  ├─ 🔥 [CORE] pmad_no_gut_monopoles_and_minimal_chiral_irreducibility  ➔ Outbound to: Axioms.Trajectory, Vorticity.PhaseVorticityTensor
│  ├─ 🔥 [CORE] pmad_sakharov_baryogenesis_from_simplex_symmetry_breaking  ➔ Outbound to: Axioms.Trajectory, Vorticity.PhaseVelocityGradient, Vorticity.PhaseVorticityTensor
└──────────────────────────────────────────────────────────────────────┘
```
</details>

---

## High Level Core Verified Architecture
The code tree is mapped inside the `PMADLean/` library module to mirror the specific derivation pathways of the manuscript, emphasizing inter-module implication arrows:
1. **`Axioms.lean` (Axioms A1–A4):** Formally initializes the fundamental non-spatial function manifold background (`PhaseState := N → ℝ`). Certifies Axiom A2 (Attractor Determinism) by synthesizing the implicit `Pi.topologicalSpace` product topology natively over the function mapping space to guarantee uniform convergence under asymptotic long-time tracking filters (`Tendsto`).
2. **`Dynamics.lean` (Equations 2, 20–24, & 75–77):** Establishes the non-autonomous flow evolution equations driven by drive-locked quasienergies, phase-mediated coupling parameters, and bounded noise boundaries (`|ξ_i(t)| ≤ B`), alongside the tangent-space variational cocycle and Covariant Lyapunov Vector (CLV) subbundle splitting. Includes:
   * `pmad_flow_converges_to_attractor` & `uniform_kuramoto_converges_to_attractor`: Proves that any bound-compliant trajectory family is trapped within a closed coordinate bounding envelope, satisfying neighborhood filter convergence onto the synchronization gauge orbit.
   * `KuramotoJacobian`, `TimeAveragedStiffnessMatrix`, & `IsVariationalSolution`: Formalizes the instantaneous Jacobian `J_{ij}(φ, t) = ∂φ̇_i / ∂φ_j`, the time-averaged stiffness operator `C_{ij} = κ_{ij}⟨cos(φ_j - φ_i)⟩_T`, and the linearized variational flow `v̇(t) = J(φ, t)v(t)`.
   * `CovariantTangentSplitting`, `uniform_kuramoto_tangent_splitting`, & `kuramoto_attractor_carries_clv_splitting`: Decomposes the tangent bundle along the synchronization gauge orbit into the neutral orbit tangent `E^c`, trivial unstable subspace `E^u = ⊥`, and `(N - 1)`-dimensional transverse stable subspace `E^s`, proving forward covariance and exponential norm contraction along `E^s` via `kuramoto_gronwall_contraction`.
   * `global_phase_gauge_invariance`: Rigorously proves that shifting all absolute coordinates uniformly by an arbitrary real translation constant (`φ ↦ φ + c`) leaves the core differential flow structure perfectly invariant.
   * `stability_under_bounded_perturbations`: Verifies that an attractor configuration remains robustly stable (`IsDynamicallyStable`) under external perturbations when bounded beneath a negative Lyapunov exponent energy threshold (`λ_max < -δ`).
3. **`Metrics.lean` (Equations 29, 47, 50, & 58):** Machine-checks the Singularity Censorship Lemma (`metric_singularity_censorship`) and endogenizes the dynamic compliance floor `ε(t) = α cot θ_CLV(t)` directly from the CLV subbundles in `Dynamics.lean`. Includes:
   * `SubspaceHyperAngle` & `CLVComplianceFloor`: Computes the principal hyper-angle `θ_CLV(t)` between `split.E_s t` and `split.E_u t` and drives `ComplianceFloor α θ` directly from the dynamical tangent-space splitting.
   * `clv_compliance_floor_pos` & `clv_regularized_stiffness_diagonal_bound`: Proves strict positivity of `CLVComplianceFloor` under sheared subbundles (`0 < θ_CLV(t) < π / 2`) and connects `TimeAveragedStiffnessMatrix` directly into `EmergentComplianceMetric`.
   * `uniform_kuramoto_clv_orthogonal_compliance`: Certifies the isotropic flat-space baseline (`θ_CLV = π / 2`, `ε = 0`) on the homogeneous synchronization attractor.
   * `stiffness_from_overlap_functional`: A re-coupled transport arrow linking synchronized trajectories from `Probability.lean` to sharp upper bounds on real phase stiffness channels.
   * `coordinate_independence`: Machine-checks that the phase velocity gradient fields are invariant under an index permutation (`σ : N ≃ N`), proving observables are independent of arbitrary geometric indexing.
   * `compliance_metric_positivity`, `compliance_metric_diagonal_bound`, `compliance_floor_monotonicity`, & `compliance_floor_divergence_bounds`: Proves strict diagonal positive definiteness, entry-wise suppression, and monotonic blow-up of the compliance floor as stable and unstable pathways collapse (`θ → 0`).
   * `resonance_monotonicity`, `attractor_dimensionality_bounds`, & `thermodynamic_density_regularity_bound`: Verifies monotonic resonance weighting, discrete spectral capacity bounds (`0 ≤ D_A ≤ |N|`), and finite trace compliance in the continuum limit (`|N| → ∞`).
4. **`Probability.lean` (Equations 5, 66, & 69):** Codifies complex continuous time-averaging over the unified phase-overlap functional `𝒪_{ij}` (`PhaseOverlapFunctional`) and the continuous volume contraction rate `Λ(t)` (`PhaseSpaceContractionRate`). Includes:
   * `overlap_limit_of_matched_noiseless_flow` & `uncoupled_flow_volume_conservation`: Proves modulus locking on matched noiseless flows and phase-volume conservation under uncoupled flows.
   * `ResonantPhaseRegime`, `pmad_flow_noise_diff_bound`, `pmad_flow_overlap_intervalIntegrable`, & `born_rule_noise_degradation_of_regime`: Bundles matched resonant flow hypotheses into a reusable structure while deriving pairwise noise bounds (`|ξ_t(i) - ξ_t(j)| ≤ 2B`) and interval integrability directly from `IsPmadFlow`.
   * `born_rule_resonance_limit` & `born_rule_derived_from_paper_dynamics`: Extracts real projection profiles from the unified complex phase-overlap space via `MacroscopicBornProbability` to prove that noiseless resonance recovers unitary Born-rule measurement statistics.
   * `data_pipeline_discretization_bound` & `pmad_trajectory_discretization_bridge`: Derives a Lipschitz velocity ceiling directly from `IsPmadFlow` via the Mean Value Theorem to prove that discrete 1D time-mesh sampling (`TimeSeriesSample`) retains strict linear error bounds `(|ω i| + ∑ j |κ i j| + B) * Δt`.
5. **`Renormalization.lean` (Equations 79–82):** Formalizes the spectral trace dimensionality selection rule `D_A` as a non-local Wilsonian filtering kernel under variation of the continuous drive scale parameter `Ω`. Includes:
   * `rg_flow_monotonicity`, `rg_flow_finite_monotonicity`, & `rg_flow_c_theorem_analog`: Proves negative-definite RG flow monotonicity and discrete Zamolodchikov C-theorem dimensional compression across scale updates (`Ω₁ ≤ Ω₂`).
   * `rg_flow_uv_bounds` & `rg_flow_ir_fixed_point`: Verifies UV baseline bounds and infrared fixed-point collapse (`D_A → 0` as `Ω → ∞`).
   * `dynamics_to_renormalization_capacity_bound`: Shows that stable attractor bounds from `Dynamics.lean` restrict the maximum fractal dimension of the space to the total finite node capacity (`D_A ≤ |N|`).
   * `continuous_rg_flow_monotonicity` & `continuous_rg_flow_finite_monotonicity`: Verifies continuous Lebesgue integral RG monotonicity over spectral densities `ρ(μ) ≥ 0`.
6. **`Vorticity.lean` (Equations 48, 49, 51, & 52):** Formalizes Phase Vorticity `Ω_{ij}` as the tensor curl of asymmetric macroscopic phase velocity gradients, synthesizes the regularized `d`-dimensional Kerr–Newman / Einstein–Yang–Mills spacetime metric driven by the endogenous CLV compliance floor, and tracks Fomin–Zelevinsky cluster-variety mutations. Includes:
   * `SynthesizedSpacetimeMetricDimCLV`, `ColoredKerrNewmanMetricDim`, & `CoordinateFreeComplianceOp`: Replaces static regularization with the endogenous `CLVComplianceFloor α split t` inside `UnifiedMacroscopicSpacetimeMetricDim` and proves positive definiteness (`complianceOp_posDef`) of `H = C + ΩᵀΩ + ε_CLV I`.
   * `NoisyCensorshipRegime` & `pmad_micro_censorship_of_regime`: Consolidates RG scale flow, substrate capacity, order-parameter lower bounds, Arnold-tongue trapping, and emergence envelopes into a single reusable regime record across noisy censorship and cluster-variety classification theorems.
   * `pmad_clv_core_collapse_censorship`, `emergentCoordinateMetric_entrywise_bound`, `pmad_unification_censorship_dim_clv_alltime`, & `pmad_micro_censorship_clv_noisy`: Constructively invert `H` with zero `h_inverse_eval` assumptions to certify all-time positivity of `ε(t) > 0` alongside uniform bounds on both `g_{00}(t)` and noisy microscale metric sums.
   * `total_vorticity_sum_zero` & `vorticity_harmonic_and_gauss_flux_uniqueness`: Proves unconditional skew-symmetry vanishing of total macroscopic vorticity (`a = 0`) and solves the 3D exterior radial harmonic and Gauss-flux equations (`Φ(r) = -2M_φ / r`, `E_r(r) = Q_φ / r²`).
   * `vorticity_tensor_antisymmetric`, `vorticity_tensor_magnitude_bound`, `vorticity_tensor_translational_invariance`, & `vorticity_tensor_gauge_invariance`: Verifies anti-symmetry, coupling bounds, translational invariance, and discrete `2π` gauge invariance of the vorticity tensor.
7. **`Incompleteness.lean` (Equations 72–74):** Maps open-system visible submanifold evolution under hidden-sector dissipation (`visible_submanifold_decoupling_limit`, `resonance_modulation_of_manifold_evolution`) and proves `closed_loop_metric_backaction_fixed_point` for Laurent-shielded cluster trajectories.
8. **`Spectrum.lean`:** Formalizes discrete frequency-probe resonance scanning (`SpectralScanConfig`, `resonanceScan`), proves IR dimensional settling (`effective_dimension_ir_settling`) and UV resonance cutoff censorship (`no_resonances_above_cutoff`), and establishes cross-dimensional mode orthogonality (`normalizedModeOverlap`, `orthogonal_modes_decouple`).
9. **`Test.lean`:** Formalizes the `Spiral-VM` classical period-finding complexity pipeline (`SpiralLatticeRegime`, `DualToneWaveform`), culminating in `stochastic_gradient_linearity`, which couples `ResonantPhaseRegime` noise bounds and `pmad_trajectory_discretization_bridge` time-mesh drift to prove a strict `O(log N)` runtime bound (`executionStepCount cfg ≤ (1 / log 2 + 3) * log N`) on classical hardware.
10. **`PhyslibBridge.lean`:** Connects PMAD's emergent gauge, Higgs, fermion, cosmological, lattice-QFT, quantum, and gravitational structures directly to upstream `Physlib`, `PhyslibAlpha`, and `QuantumInfo` types with zero custom axioms:
    * **Coordinate-Free Standard Model, Higgs, `GaugeGroupℤ₆` & `U(1)_EM` Emergence (`Equiv.Perm (Fin 5)`):** `vorticityChiralProfile_coordinate_free_perm`, `pmad_flow_spectrum_satisfies_sm_accs_coordinate_free`, `pmad_vorticity_singlet_mode_derives_higgs_potential`, and `pmad_emergent_sm_gauge_group_z6_and_unbroken_em_stabilizer` dynamically construct the species permutation `σ : Equiv.Perm (Fin 5)` for any `(3, 2)` frustrated partition `(C_supp, W_supp)`, prove all six `Physlib` anomaly cancellation equations (`accGrav`, `accSU2`, `accSU3`, `accYY`, `accQuad`, `accCube`), constructively build `pmadConstructedHiggsVacuum` with zero external VEV assumptions, certify trivial quotient action in `StandardModel.GaugeGroupℤ₆ = (SU(3) × SU(2) × U(1)) / ℤ₆`, and lock the exact unbroken vacuum stabilizer onto `UnbrokenGaugeGroupI = SU(3)_C × U(1)_EM`.
    * **3-Generation Rank-1 Yukawa Mass Hierarchy & All 5 `Physlib` Weyl Fermion Representations:** `pmadGenerationMassMatrix` and `pmad_three_gen_yukawa_hierarchy_and_five_fermion_reps` lock the generation count to `3` (`GenerationSector`), prove that the phase-locked democratic Yukawa overlap matrix coupled to `pmadConstructedHiggsVacuum` has strictly positive trace (`3 y₀ μ² / (2ℓ)`), zero determinant, and vanishing `2 × 2` minors (one heavy 3rd-generation fermion and two massless 1st/2nd-generation states) with `O(|δ|)` detuned mass-splitting bounds, and prove exact `ℤ₆` kernel triviality across all five `Physlib` Weyl fermion representations (`QuarkDoublet`, `UpSinglet`, `DownSinglet`, `LeptonDoublet`, `LeptonSinglet`).
    * **3D Kuramoto Lattice Continuum Limit & Emergent Gravity:** `kuramoto_3d_lattice_continuum_spatialLaplacian_limit`, `radial_spatialLaplacian_zero_derives_charged_harmonic_field`, `pmad_emergent_spherical_laplacian_recovers_upstream_schwarzschild`, `pmad_emergent_rn_profile_recovers_upstream_rn`, `pmad_emergent_rnds_profile_recovers_upstream_rnds_and_kretschmann`, and `pmad_emergent_spheroidal_rn_recovers_upstream_spheroidal` derive the 3D continuum spatial Laplacian and `1/r` Newtonian/Coulomb potentials directly from `KuramotoJacobian` without postulating 1D radial ODEs, recovering `PhyslibAlpha`'s Schwarzschild, RN/RNdS, spheroidal RN, conformal, TT gravitational wave, and Sakharov spectral-action equations.
    * **Colored Kerr–Newman Horizon Censorship & SM Anomaly Selection:** `coloredKerrNewman_colorless_reduction`, `coloredKerrNewman_abelian_cartan_equivalence`, `coloredKerrNewman_singularity_censorship`, and `pmad_sm_anomaly_cancellation_constrains_colored_kerr_newman_horizon` unify `FourDimChiralVorticityRegimeCoordFree` and `Physlib` anomaly cancellation with `ColoredKerrNewmanMetricDim`, locking `N_c = 3` and `accSU3 = 0`, quantizing `Q_em` in multiples of `e / 6`, proving IR color-singlet reduction to standard Kerr–Newman, and certifying entrywise horizon regularity `|g_{μν}| ≤ (ε + Q_eff²)⁻¹` for all `ε > 0`.
    * **Cosmic Smoothness/Flatness, Axion-Free Strong CP, No-Monopole Irreducibility & Sakharov Baryogenesis:** `pmad_kuramoto_attractor_derives_flat_isotropic_flrw`, `pmad_strong_cp_theta_zero_without_axion`, `pmad_no_gut_monopoles_and_minimal_chiral_irreducibility`, and `pmad_sakharov_baryogenesis_from_simplex_symmetry_breaking` derive exponential homogenization from heterogeneous noisy initial conditions onto a spatially flat (`k = 0`) zero-anisotropic-stress `FLRWSpacetime` (`bardeenPhi = bardeenPsi`), prove `θ̄_QCD = 0` and trivial `OpenSquareLattice` Wilson-loop holonomy without an axion, establish absence of `SU(5)` GUT monopoles alongside minimal 4D Dirac Clifford and `(3, 2)` simplex irreducibility, and prove spontaneous matter–antimatter asymmetry (`|posSector| - |weakSector| = +1 > 0` across 3 generations) via `C`/`CP` coupling-transpose duality.

---





---

## Quick Start & Compilation

To pull down the precompiled Mathlib binary dependencies and build this PMAD proof matrix locally, follow these standard `elan` / `lake` commands:

```bash
# 1. Clone the repository
git clone https://github.com/cinquemb/PMAD-lean
cd PMAD-lean

# 2. Resync package toolchains and compile manifests
lake update

# 3. Pull down precompiled Mathlib binaries from the community cache
lake exe cache get

# 4. Execute the complete verification compilation pass
lake build
```

Upon a successful pass, the typechecker will verify all custom theorem dependencies and report a clean build configuration. Active section variable linter warnings are left active by design to cleanly audit unconstrained degrees of freedom reserved for downstream many-body extensions.

---

## Publication Context & Citation

For the LaTeX declarations block or manuscript citations, please use:

```bibtex
@software{mcfarlaneblake2026pmad,
  author = {McFarlane-Blake, Cinque},
  title = {PMAD-lean: Formal Verification of Phase-Mediated Attractor Dynamics},
  year = {2026},
  publisher = {GitHub},
  journal = {GitHub Repository},
  howpublished \(= {\url{https://github.com/cinquemb/PMAD-lean}} \)}
```


