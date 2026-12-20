# PMAD-lean: Formal Verification of Phase-Mediated Attractor Dynamics

[![Zenodo](https://zenodo.org/badge/DOI/10.5281/zenodo.18511169.svg)](https://doi.org/10.5281/zenodo.18511169)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0005--5585--0584-brightgreen)](https://orcid.org/0009-0005-5585-0584)
[![SSRN](https://img.shields.io/badge/SSRN-10.2139/ssrn.6837299-brightblue)](https://dx.doi.org/10.2139/ssrn.6837299)
[![iNSpire HEP](https://img.shields.io/badge/iNSpire%20HEP-3167050-brightred)](https://inspirehep.net/authors/3167050)


An open-source mathematical repository containing the formal machine-checked verification of **Phase-Mediated Attractor Dynamics (PMAD)**, coded and verified using the **Lean 4** interactive theorem prover and the **Mathlib** ecosystem (and compiling Physlib postulates)

This library codifies the theoretical foundations presented in the companion manuscript, demonstrating that classical metric spacetime geometry, emergent effective force fields, and quantum measurement statistics (the Born rule) arise natively as reductions of non-autonomous phase-space attractor selection rather than fundamental postulates.

## Repository Status
* **Toolchain Snapshot:** `v4.37.0` (Aligned with Mathlib's modular infrastructure)
* **Compilation Status:** 100% Successful Pass (`12,006 jobs built clean`)
* **Logical Cloture:** Fully mathematically closed without placeholders (`sorry`-free core)

## Automated Kernel Smuggling & Axiom Audit (`scripts/audit_smuggling.lean`)

To verify axiom transparency and separate pure dynamical/algebraic derivations from explicit cross-theory constitutive bridge equalities (linking PMAD operators to `Physlib` and `PhyslibAlpha`), the repository includes a kernel-level Lean 4 metaprogramming audit across all 10 modules (`lake env lean scripts/audit_smuggling.lean`):

| Audit Layer | Metric | Count | Notes |
|---|---|---:|---|
| **Kernel `Expr` Audit** | Non-generated theorems audited | **274** | Across all 10 `PMADLean` modules (excluding projections & `sizeOf` lemmas) |
| **Kernel `Expr` Audit** | Pure derivations (`0` bridge eqs / axioms) | **241** | **88.0%** of theorems require no constitutive equality hypotheses |
| **Kernel `Expr` Audit** | `[ACTIVE_CONSTITUTIVE_EQ]` hypotheses | **36** | Explicit interface equalities (`MicroscaleStiffnessOp`, `AmplitudeWeight`, etc.) |
| **Kernel `Expr` Audit** | `[LEGACY_CONSTITUTIVE_EQ]` hypotheses | **3** | Early `Vorticity.lean` scaffolding superseded by `PhyslibBridge.lean` |
| **Kernel `Expr` Audit** | `[KERNEL_UNUSED]` hypotheses | **4** | All 4 are explicit `_`-prefixed regime context binders |
| **Kernel Axiom Audit** | Non-standard / custom axioms | **0** | `Lean.collectAxioms` confirms only `propext`, `Classical.choice`, `Quot.sound` |
| **Source AST Audit** | Total `Prop` hypotheses inspected | **566** | `536` directly used, `0` `UNUSED_CANDIDATE`, `285` referenced cross-file |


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
│  ├─ ⚙️ [DEF]  WeaveVertexType                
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
│  ├─ 🔥 [CORE] kuramoto_flow_converges_to_attractor  ➔ Outbound to: Axioms.Trajectory, Axioms.PhaseState, Axioms.AttractorSet
│  ├─ 🔥 [CORE] kuramoto_sync_flow_converges_to_attractor  ➔ Outbound to: Axioms.PhaseState, Axioms.AttractorSet
│  ├─ ⬜ [TRIV] jordan_ineq_nonneg             
│  ├─ 🔥 [CORE] kuramoto_gauge_orbit_forward_invariant  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] kuramoto_attractor_carries_clv_splitting  ➔ Outbound to: Axioms.Trajectory
│  ├─ ⬜ [TRIV] jordan_signed_mul_sin          
│  ├─ 🔥 [CORE] uniform_kuramoto_detuning_to_dissipation  ➔ Outbound to: Axioms.Trajectory, Axioms.UbiquitousResonance
│  ├─ 🔥 [CORE] resonant_kuramoto_detuning_to_dissipation  ➔ Outbound to: Axioms.UbiquitousResonance, Axioms.Trajectory
│  ├─ 🔥 [CORE] tubular_gauge_attractor_of_contraction  ➔ Outbound to: Axioms.Trajectory, Axioms.PhaseState, Axioms.AttractorSet
│  ├─ 🔥 [CORE] pmad_flow_converges_to_attractor  ➔ Outbound to: Axioms.Trajectory, Axioms.PhaseState, Axioms.AttractorSet
│  ├─ 🔥 [CORE] pmad_flow_attractor_and_clv_splitting  ➔ Outbound to: Axioms.Trajectory, Axioms.PhaseState, Axioms.AttractorSet
│  ├─ 🔥 [CORE] uniform_kuramoto_converges_to_attractor  ➔ Outbound to: Axioms.PhaseState, Axioms.AttractorSet, Axioms.UbiquitousResonance
│  ├─ 🔥 [CORE] resonant_kuramoto_converges_to_attractor  ➔ Outbound to: Axioms.UbiquitousResonance, Axioms.PhaseState, Axioms.AttractorSet
│  ├─ 🔥 [CORE] kuramoto_strong_coupling_limit_to_pmad_attractor  ➔ Outbound to: Axioms.UbiquitousResonance, Axioms.PhaseState, Axioms.Trajectory, Axioms.AttractorSet
│  ├─ 🔥 [CORE] global_phase_gauge_invariance   ➔ Outbound to: Axioms.Trajectory
│  ├─ ⬜ [TRIV] stability_under_bounded_perturbations 
│  ├─ ⬜ [TRIV] eventually_sign_preserved_of_tendsto 
│  ├─ ⬜ [TRIV] cell_mutation_scale_bounds     
│  ├─ 🔥 [CORE] laurent_shielded_mutation_invariant  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] cluster_flow_converges_to_attractor  ➔ Outbound to: Axioms.Trajectory, Axioms.PhaseState, Axioms.AttractorSet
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
│  ├─ 🔥 [CORE] born_rule_noise_degradation_bound_derive_ftc_evolution  ➔ Outbound to: Dynamics.kuramoto_gauge_orbit_forward_invariant, Axioms.Trajectory, Dynamics.IsPmadFlow, Dynamics.pmad_flow_converges_to_attractor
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
│  ├─ 🔥 [CORE] stiffness_from_overlap_functional  ➔ Outbound to: Probability.PhaseOverlapFunctional, Axioms.Trajectory, Dynamics.IsPmadFlow
│  ├─ ⬜ [TRIV] compliance_metric_diagonal_bound 
│  ├─ 🔥 [CORE] vorticity_tensor_magnitude_bound  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] vorticity_tensor_translational_invariance  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] vorticity_tensor_gauge_invariance  ➔ Outbound to: Axioms.Trajectory
│  ├─ ⬜ [TRIV] compliance_floor_monotonicity  
│  ├─ ⬜ [TRIV] compliance_floor_divergence_bounds 
│  ├─ 🔥 [CORE] uniform_kuramoto_clv_orthogonal_compliance  ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow, Dynamics.uniform_kuramoto_tangent_splitting
│  ├─ 🔥 [CORE] clv_compliance_floor_pos        ➔ Outbound to: Axioms.Trajectory, Dynamics.TimeAveragedStiffnessMatrix, Dynamics.CovariantTangentSplitting
│  ├─ 🔥 [CORE] clv_regularized_stiffness_diagonal_bound  ➔ Outbound to: Axioms.Trajectory, Dynamics.sheared_kuramoto_tangent_splitting, Dynamics.shearedTrajectory, Dynamics.IsPmadFlow, Dynamics.TimeAveragedStiffnessMatrix, Dynamics.CovariantTangentSplitting
│  ├─ 🔥 [CORE] sheared_clv_compliance_floor_pos  ➔ Outbound to: Dynamics.shearedStableVec, Dynamics.sheared_kuramoto_tangent_splitting, Dynamics.shearedUnstableVec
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
│  ├─ 🔥 [CORE] compliance_floor_bounds_rg_spectrum  ➔ Outbound to: Metrics.metric_singularity_censorship, Metrics.AttractorDimensionality, Metrics.EmergentComplianceMetric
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
<summary><b>View Module Elements (99 items)</b></summary>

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
│  ├─ ⚙️ [DEF]  SynthesizedSpacetimeMetric1     ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory, Dynamics.ClusterSeed, Metrics.AttractorDimensionality, Probability.PhaseOrderParameter
│  ├─ ⚙️ [DEF]  SynthesizedSpacetimeMetricDim   ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory, Metrics.SubspaceHyperAngle, Metrics.CLVComplianceFloor, Metrics.AttractorDimensionality, Probability.PhaseOrderParameter
│  ├─ ⚙️ [DEF]  SynthesizedSpacetimeMetricDimCLV  ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory, Dynamics.CovariantTangentSplitting, Metrics.CLVComplianceFloor, Metrics.AttractorDimensionality, Probability.PhaseOrderParameter
│  ├─ ⚙️ [DEF]  TransportArrow                 
│  ├─ ⚙️ [DEF]  PureMicroscaleMetric            ➔ Outbound to: Axioms.Trajectory, Dynamics.ClusterSeed
│  ├─ ⚙️ [DEF]  mutate_seed_seq                 ➔ Outbound to: Dynamics.mutate_seed, Dynamics.ClusterSeed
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
│  ├─ ⚙️ [DEF]  NoisyCensorshipRegime           ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory, Probability.IsInArnoldTongue, Dynamics.IsPmadFlow, Probability.PhaseOverlapFunctional, Probability.PhaseOrderParameter
│  ├─ 🔥 [CORE] vorticity_tensor_antisymmetric  ➔ Outbound to: Axioms.Trajectory
│  ├─ ⬜ [TRIV] compliance_floor_prevents_spacetime_singularity 
│  ├─ 🔥 [CORE] pmad_unification_censorship     ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory, Dynamics.ClusterSeed, Dynamics.IsAdmissibleAttractor, Probability.PhaseOrderParameter
│  ├─ 🔥 [CORE] pmad_unification_censorship_dim  ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory, Dynamics.IsAdmissibleAttractor, Probability.PhaseOrderParameter
│  ├─ 🔥 [CORE] phase_space_occupation_density_sum_bound  ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory, Dynamics.PhaseFlowDerivative
│  ├─ 🔥 [CORE] pmad_unification_censorship_dim_alltime  ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory, Metrics.CLVComplianceFloor, Probability.PhaseOrderParameter, Metrics.clv_compliance_floor_pos
│  ├─ 🔥 [CORE] pmad_clv_core_collapse_censorship  ➔ Outbound to: Axioms.Trajectory, Metrics.SubspaceHyperAngle, Dynamics.CovariantTangentSplitting, Metrics.CLVComplianceFloor, Metrics.clv_compliance_floor_pos
│  ├─ 🔥 [CORE] pmad_unification_censorship_dim_clv_alltime  ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory, Metrics.SubspaceHyperAngle, Dynamics.CovariantTangentSplitting, Metrics.CLVComplianceFloor, Probability.PhaseOrderParameter, Metrics.clv_compliance_floor_pos
│  ├─ ⬜ [TRIV] matrix_grid_double_sum_bound   
│  ├─ ⬜ [TRIV] complex_norm_from_real_bound   
│  ├─ 🔥 [CORE] phase_overlap_locked_time_collapse  ➔ Outbound to: Probability.PhaseOverlapFunctional, Axioms.Trajectory, Dynamics.IsPmadFlow, Probability.born_rule_noise_degradation_bound_derive_ftc_evolution
│  ├─ 🔥 [CORE] complex_norm_error_bound_single_slot  ➔ Outbound to: Axioms.Trajectory, Probability.AmplitudeWeight, Probability.PhaseOverlapFunctional, Probability.born_rule_noise_degradation_of_regime, Probability.ResonantPhaseRegime
│  ├─ 🔥 [CORE] complex_norm_error_bound_matrix_grid  ➔ Outbound to: Probability.PhaseOverlapFunctional, Axioms.Trajectory, Probability.AmplitudeWeight, Probability.ResonantPhaseRegime
│  ├─ 🔥 [CORE] derive_order_parameter_handshake_from_dynamics  ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory, Probability.AmplitudeWeight, Probability.PhaseOverlapFunctional, Probability.ResonantPhaseRegime, Probability.PhaseOrderParameter
│  ├─ 🔥 [CORE] derive_arnold_tongue_emergence_identity  ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory, Probability.IsInArnoldTongue, Dynamics.IsPmadFlow, Probability.PhaseOverlapFunctional, Probability.PhaseOrderParameter
│  ├─ 🔥 [CORE] pmad_micro_censorship_alltime   ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory, Probability.IsInArnoldTongue, Probability.AmplitudeWeight, Probability.PhaseOverlapFunctional, Probability.ResonantPhaseRegime, Probability.PhaseOrderParameter
│  ├─ 🔥 [CORE] pmad_micro_censorship_of_regime  ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory, Renormalization.dynamics_to_renormalization_capacity_bound, Renormalization.rg_flow_finite_monotonicity, Dynamics.IsAdmissibleAttractor, Metrics.AttractorDimensionality, Probability.PhaseOrderParameter
│  ├─ ⚙️ [DEF]  MicroscaleStiffnessOp           ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  MicroscaleVorticityOp           ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  QuadraticVorticityTransport     ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  CoordinateFreeComplianceOp      ➔ Outbound to: Axioms.Trajectory, Metrics.CLVComplianceFloor, Dynamics.CovariantTangentSplitting
│  ├─ 🔥 [CORE] microscaleVorticityOp_transpose  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] quadraticVorticityTransport_eq_transpose_mul  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] microscaleStiffnessOp_isSymm    ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] complianceOp_posDef             ➔ Outbound to: Axioms.Trajectory, Metrics.SubspaceHyperAngle, Dynamics.CovariantTangentSplitting, Metrics.CLVComplianceFloor, Metrics.clv_compliance_floor_pos
│  ├─ ⚙️ [DEF]  EmergentCoordinateMetricData   
│  ├─ ⚙️ [DEF]  buildEmergentCoordinateMetricData  ➔ Outbound to: Metrics.SubspaceHyperAngle, Axioms.Trajectory, Dynamics.CovariantTangentSplitting
│  ├─ 🔥 [CORE] emergentCoordinateMetric_entrywise_bound  ➔ Outbound to: Axioms.Trajectory, Metrics.SubspaceHyperAngle, Dynamics.IsAdmissibleAttractor, Dynamics.CovariantTangentSplitting, Metrics.CLVComplianceFloor, Metrics.clv_compliance_floor_pos
│  ├─ 🔥 [CORE] pmad_micro_censorship_clv_noisy  ➔ Outbound to: Axioms.Trajectory, Metrics.SubspaceHyperAngle, Metrics.AttractorDimensionality, Dynamics.IsAdmissibleAttractor, Dynamics.CovariantTangentSplitting, Metrics.CLVComplianceFloor, Metrics.clv_compliance_floor_pos
│  ├─ ⬜ [TRIV] macroscopic_geodesic_completeness_invariant 
│  ├─ ⬜ [TRIV] eventually_sign_preserved_of_tendsto 
│  ├─ ⬜ [TRIV] eventually_neg_sign_preserved_of_tendsto 
│  ├─ 🔥 [CORE] vorticity_tensor_limit_bridges_cluster_seed  ➔ Outbound to: Axioms.Trajectory, Dynamics.ClusterSeed
│  ├─ 🔥 [CORE] total_vorticity_sum_zero        ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  HarmonicElectroVorticityField   ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory
│  ├─ 🔥 [CORE] vorticity_harmonic_and_gauss_flux_uniqueness  ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory
│  ├─ 🔥 [CORE] vorticity_to_cluster_sign_bridge  ➔ Outbound to: Probability.PhaseOverlapFunctional, Axioms.Trajectory, Dynamics.IsPmadFlow, Dynamics.ClusterSeed
│  ├─ 🔥 [CORE] derived_vorticity_to_cluster_bridge  ➔ Outbound to: Axioms.Trajectory, Probability.MacroscopicBornProbability, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Probability.born_rule_noise_degradation_of_regime, Probability.ResonantPhaseRegime
│  ├─ 🔥 [CORE] derived_vorticity_to_cluster_sign_bridge  ➔ Outbound to: Axioms.Trajectory, Probability.MacroscopicBornProbability, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Probability.ResonantPhaseRegime
│  ├─ 🔥 [CORE] pmad_uniform_positive_channel_implies_seed_positive  ➔ Outbound to: Axioms.Trajectory, Probability.MacroscopicBornProbability, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Probability.ResonantPhaseRegime
│  ├─ 🔥 [CORE] pmad_realizes_local_acyclic_channel  ➔ Outbound to: Axioms.Trajectory, Probability.MacroscopicBornProbability, Dynamics.IsLocallyAcyclicAt, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Probability.ResonantPhaseRegime
│  ├─ 🔥 [CORE] pmad_realizes_mutation_scale_bound  ➔ Outbound to: Axioms.Trajectory, Probability.MacroscopicBornProbability, Dynamics.IsLocallyAcyclicAt, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Dynamics.cell_mutation_scale_bounds, Dynamics.mutate_seed, Probability.ResonantPhaseRegime
│  ├─ 🔥 [CORE] mutate_seed_of_positive_positive  ➔ Outbound to: Dynamics.mutate_seed, Dynamics.ClusterSeed
│  ├─ 🔥 [CORE] pmad_realizes_mutation_increment  ➔ Outbound to: Axioms.Trajectory, Probability.MacroscopicBornProbability, Dynamics.IsLocallyAcyclicAt, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Dynamics.mutate_seed, Probability.ResonantPhaseRegime
│  ├─ ⬜ [TRIV] tendsto_mutate_matrix_real     
│  ├─ 🔥 [CORE] tendsto_mutate_matrix_real_seq  ➔ Outbound to: Dynamics.ClusterSeed
│  ├─ 🔥 [CORE] mutate_matrix_real_seq_cast     ➔ Outbound to: Dynamics.mutate_seed, Dynamics.ClusterSeed
│  ├─ 🔥 [CORE] mutation_seq_limit_transport    ➔ Outbound to: Dynamics.ClusterSeed
│  ├─ 🔥 [CORE] eventual_sign_along_path        ➔ Outbound to: Dynamics.ClusterSeed
│  ├─ 🔥 [CORE] pmad_realizes_eventual_sign_along_path  ➔ Outbound to: Axioms.Trajectory, Probability.MacroscopicBornProbability, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Probability.ResonantPhaseRegime
│  ├─ ⬜ [TRIV] tendsto_mutate_c_matrix_real   
│  ├─ ⬜ [TRIV] tendsto_mutate_c_matrix_real_seq 
│  ├─ ⬜ [TRIV] pmad_c_vector_sign_coherence_obstruction 
│  ├─ ⬜ [TRIV] extended_mutation_seq_limit_transport 
│  ├─ ⬜ [TRIV] tendsto_mutate_g_matrix_real   
│  ├─ ⬜ [TRIV] extended_g_matrix_seq_limit_transport_helper 
│  ├─ ⬜ [TRIV] extended_g_matrix_seq_limit_transport 
│  ├─ 🔥 [CORE] pmad_drives_extended_g_matrix_transport  ➔ Outbound to: Axioms.Trajectory, Probability.MacroscopicBornProbability, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Probability.ResonantPhaseRegime
│  ├─ ⬜ [TRIV] evaluate_chart_path_eq_mutate_joint_seq 
│  ├─ 🔥 [CORE] pmad_realizes_exchange_graph_morphism  ➔ Outbound to: Axioms.Trajectory, Probability.MacroscopicBornProbability, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Probability.ResonantPhaseRegime
│  ├─ ⬜ [TRIV] evaluate_chart_path_generalized 
│  ├─ ⬜ [TRIV] quasienergy_sideband_invariance_under_mutation 
│  ├─ 🔥 [CORE] pmad_morphism_respects_path_concatenation  ➔ Outbound to: Axioms.Trajectory, Probability.MacroscopicBornProbability, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Probability.ResonantPhaseRegime
│  ├─ ⬜ [TRIV] macro_current_invariant_under_mutation 
│  ├─ 🔥 [CORE] mutation_attractor_recurrent_intersection  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] variety_invariant_is_sufficient_classification  ➔ Outbound to: Axioms.Trajectory, Dynamics.ClusterSeed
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
│  ├─ 🔥 [CORE] resonance_modulation_of_manifold_evolution  ➔ Outbound to: Axioms.UbiquitousResonance, Metrics.resonance_monotonicity, Metrics.DynamicSpatialAdjacency
│  ├─ 🔥 [CORE] hidden_sector_backaction_invariant  ➔ Outbound to: Axioms.Trajectory, Axioms.PhaseState, Axioms.IsDynamicallyStable, Dynamics.ClusterSeed, Axioms.AttractorSet, Dynamics.mutate_seed
│  ├─ 🔥 [CORE] mutation_preserves_metric_regularity  ➔ Outbound to: Dynamics.mutate_seed, Dynamics.ClusterSeed
│  ├─ 🔥 [CORE] attractor_trajectory_to_metric_link  ➔ Outbound to: Axioms.PhaseState, Axioms.Trajectory, Probability.MacroscopicBornProbability, Axioms.IsDynamicallyStable, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Dynamics.IsPmadFlow, Axioms.AttractorSet, Probability.born_rule_noise_degradation_of_regime, Probability.ResonantPhaseRegime
│  ├─ 🔥 [CORE] closed_loop_metric_backaction_fixed_point  ➔ Outbound to: Axioms.Trajectory, Axioms.PhaseState, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Dynamics.cluster_flow_converges_to_attractor, Dynamics.IsClassOneStable, Dynamics.IsPmadFlow, Axioms.AttractorSet, Probability.born_rule_noise_degradation_of_regime, Probability.ResonantPhaseRegime, Dynamics.IsLaurentShielded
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
│  ├─ ⚙️ [DEF]  normalizedModeOverlap           ➔ Outbound to: Metrics.phaseNorm, Metrics.phaseInnerProduct
│  ├─ ⚙️ [DEF]  HasCrossDimensionalOverlap     
│  ├─ ⬜ [TRIV] resonanceScan_mem_spec         
│  ├─ 🔥 [CORE] effective_dimension_ir_settling  ➔ Outbound to: Renormalization.rg_flow_c_theorem_analog, Metrics.AttractorDimensionality
│  ├─ 🔥 [CORE] effective_dimension_capacity_bounds  ➔ Outbound to: Metrics.attractor_dimensionality_bounds, Metrics.AttractorDimensionality
│  ├─ 🔥 [CORE] no_resonances_above_cutoff      ➔ Outbound to: Metrics.CLVComplianceFloor, Metrics.EmergentComplianceMetric
│  ├─ 🔥 [CORE] dynamic_stiffness_compliance_bound  ➔ Outbound to: Metrics.compliance_metric_diagonal_bound, Metrics.EmergentComplianceMetric
│  ├─ 🔥 [CORE] normalizedModeOverlap_comm      ➔ Outbound to: Metrics.phaseNorm, Metrics.phaseInnerProduct
│  ├─ 🔥 [CORE] normalizedModeOverlap_nonneg    ➔ Outbound to: Metrics.phaseInnerProduct
│  ├─ 🔥 [CORE] orthogonal_modes_decouple       ➔ Outbound to: Axioms.UbiquitousResonance, Metrics.phaseInnerProduct
│  ├─ 🔥 [CORE] cross_dimensional_resonance_modulation  ➔ Outbound to: Axioms.UbiquitousResonance, Incompleteness.VisibleSubmanifoldEvolution, Incompleteness.resonance_modulation_of_manifold_evolution, Incompleteness.EmergentEffectiveForce, Metrics.DynamicSpatialAdjacency
│  ├─ 🔥 [CORE] visible_sector_spectral_decoupling  ➔ Outbound to: Incompleteness.VisibleSubmanifoldEvolution, Incompleteness.visible_submanifold_decoupling_limit, Incompleteness.EmergentEffectiveForce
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
│  ├─ 🔥 [CORE] pmad_rg_attractor_convergence_time  ➔ Outbound to: Axioms.Trajectory, Renormalization.dynamics_to_renormalization_capacity_bound, Renormalization.rg_flow_c_theorem_analog, Dynamics.IsPmadFlow, Dynamics.pmad_flow_converges_to_attractor, Dynamics.IsAdmissibleAttractor, Metrics.AttractorDimensionality
│  ├─ 🔥 [CORE] gradient_descent_runtime_linearity  ➔ Outbound to: Renormalization.rg_flow_c_theorem_analog, Metrics.AttractorDimensionality
│  ├─ 🔥 [CORE] dual_tone_attractor_smoothing   ➔ Outbound to: Renormalization.rg_flow_c_theorem_analog, Metrics.AttractorDimensionality
│  ├─ ⬜ [TRIV] mean_field_velocity_bounded    
│  ├─ ⬜ [TRIV] global_non_linear_lattice_convergence 
│  ├─ 🔥 [CORE] stochastic_gradient_linearity   ➔ Outbound to: Axioms.Trajectory, Probability.MacroscopicBornProbability, Probability.TimeSeriesSample, Probability.AmplitudeWeight, Probability.pmad_trajectory_discretization_bridge, Probability.born_rule_noise_degradation_of_regime, Probability.ResonantPhaseRegime
└──────────────────────────────────────────────────────────────────────┘
```
</details>

```text
       │
       ▼ [Cross-Module Dependency Pipeline]
```
### 📦 PhyslibBridge.lean (Show equivalence with Physlib)
<details open>
<summary><b>View Module Elements (143 items)</b></summary>

```text
┌─── [PhyslibBridge.lean] ──────────────────────────────────────────────────┐
│  ├─ ⚙️ [DEF]  K0                             
│  ├─ ⚙️ [DEF]  K1                             
│  ├─ ⚙️ [DEF]  bundledPmadPhaseDampingChannel 
│  ├─ ⚙️ [DEF]  nodalFlux                       ➔ Outbound to: Axioms.Trajectory, Vorticity.PhaseVorticityTensor
│  ├─ ⚙️ [DEF]  posSector                       ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  simplexFrustration              ➔ Outbound to: Spectrum.resonanceScan
│  ├─ ⚙️ [DEF]  RealizedBySpectralScan          ➔ Outbound to: Vorticity.PhaseVorticityTensor, Spectrum.resonanceScan, Spectrum.SpectralScanConfig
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
│  ├─ 🔥 [CORE] activeVorticityChannels_card_bounds  ➔ Outbound to: Axioms.Trajectory, Vorticity.PhaseVorticityTensor, Dynamics.IsPmadFlow
│  ├─ 🔥 [CORE] weakSector_card_eq_two          ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] vorticityChiralProfile_coordinate_free_perm  ➔ Outbound to: Axioms.Trajectory, Vorticity.PhaseVorticityTensor
│  ├─ ⚙️ [DEF]  FourDimChiralVorticityRegimeCoordFree  ➔ Outbound to: Axioms.Trajectory, Metrics.AttractorDimensionality, Vorticity.PhaseVorticityTensor
│  ├─ ⚙️ [DEF]  FourDimChiralVorticityRegimeCoordFree.k_s  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] FourDimChiralVorticityRegimeCoordFree.hk_bounds  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] vorticity_four_dim_independent_channel_count  ➔ Outbound to: Vorticity.vorticity_tensor_antisymmetric, Axioms.Trajectory, Metrics.AttractorDimensionality, Vorticity.PhaseVorticityTensor
│  ├─ 🔥 [CORE] emergent_chiral_vorticity_and_sm_spectrum  ➔ Outbound to: Axioms.Trajectory, Renormalization.rg_flow_c_theorem_analog, Metrics.AttractorDimensionality, Vorticity.PhaseVorticityTensor
│  ├─ 🔥 [CORE] FourDimChiralVorticityRegimeCoordFree.exists_perm_hypercharges  ➔ Outbound to: Axioms.Trajectory, Vorticity.PhaseVorticityTensor
│  ├─ ⚙️ [DEF]  nodalFluxDim                    ➔ Outbound to: Axioms.Trajectory, Vorticity.PhaseVorticityTensor
│  ├─ ⚙️ [DEF]  posSectorDim                    ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  weakSectorDim                   ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  simplexFrustrationDim          
│  ├─ ⚙️ [DEF]  vorticityUpperChannels         
│  ├─ ⬜ [TRIV] vorticityUpperChannels_card    
│  ├─ ⚙️ [DEF]  activeVorticityChannelsDim      ➔ Outbound to: Axioms.Trajectory, Vorticity.PhaseVorticityTensor
│  ├─ ⚙️ [DEF]  derivedWindingDim               ➔ Outbound to: Axioms.Trajectory, Vorticity.PhaseVorticityTensor
│  ├─ ⚙️ [DEF]  vorticityChiralProfileDim       ➔ Outbound to: Axioms.Trajectory, Vorticity.PhaseVorticityTensor, Dynamics.IsPmadFlow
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
│  ├─ 🔥 [CORE] overlap_weighted_anomaly_inflow  ➔ Outbound to: Metrics.phaseInnerProduct, Spectrum.normalizedModeOverlap_nonneg, Spectrum.normalizedModeOverlap
│  ├─ 🔥 [CORE] orthogonal_bulk_modes_zero_inflow  ➔ Outbound to: Spectrum.HasCrossDimensionalOverlap, Metrics.phaseInnerProduct, Spectrum.orthogonal_modes_decouple, Spectrum.normalizedModeOverlap
│  ├─ 🔥 [CORE] demoSpec_ir_dim                 ➔ Outbound to: Metrics.AttractorDimensionality
│  ├─ 🔥 [CORE] demoCoupling5_nodalFlux         ➔ Outbound to: Vorticity.PhaseVorticityTensor, Vorticity.PhaseVelocityGradient
│  ├─ ⬜ [TRIV] demoCoupling5_posSector        
│  ├─ ⬜ [TRIV] demoCoupling5_weakSector       
│  ├─ ⬜ [TRIV] demoCoupling5_col_supp         
│  ├─ 🔥 [CORE] demoCoupling5_weak_supp         ➔ Outbound to: Vorticity.PhaseVorticityTensor, Vorticity.PhaseVelocityGradient
│  ├─ 🔥 [CORE] demoCoupling4_vorticity         ➔ Outbound to: Vorticity.PhaseVorticityTensor, Vorticity.PhaseVelocityGradient
│  ├─ ⬜ [TRIV] demo_active_channels_eq        
│  ├─ ⬜ [TRIV] demo_derived_winding           
│  ├─ 🔥 [CORE] stationary_twist_is_subbundle_plateau2  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] stationary_twist_is_subbundle_plateau4  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] fourDimChiralVorticityRegimeCoordFree_nonempty  ➔ Outbound to: Vorticity.PhaseVorticityTensor, Dynamics.IsPmadFlow
│  ├─ 🔥 [CORE] physlib_quantum_probability_general_bridge  ➔ Outbound to: Axioms.Trajectory, Probability.MacroscopicBornProbability, Probability.AmplitudeWeight, Probability.born_rule_noise_degradation_of_regime, Probability.ResonantPhaseRegime
│  ├─ 🔥 [CORE] amplitude_weight_equals_quantum_norm  ➔ Outbound to: Probability.AmplitudeWeight
│  ├─ 🔥 [CORE] physlib_off_diagonal_decoherence_bound  ➔ Outbound to: Axioms.Trajectory, Probability.MacroscopicBornProbability, Probability.pmad_flow_noise_diff_bound, Probability.AmplitudeWeight, Probability.born_rule_noise_degradation_of_regime, Probability.ResonantPhaseRegime
│  ├─ ⬜ [TRIV] bundled_pmad_channel_evaluation 
│  ├─ 🔥 [CORE] pmad_flow_tracks_bundled_cptp_output  ➔ Outbound to: Axioms.Trajectory, Probability.MacroscopicBornProbability, Probability.AmplitudeWeight, Dynamics.IsPmadFlow, Dynamics.TimeAveragedStiffnessMatrix, Probability.ResonantPhaseRegime
│  ├─ 🔥 [CORE] timeAveragedStiffness_on_gauge_orbit  ➔ Outbound to: Dynamics.kuramoto_gauge_orbit_forward_invariant, Axioms.Trajectory, Dynamics.IsPmadFlow, Dynamics.TimeAveragedStiffnessMatrix
│  ├─ 🔥 [CORE] pmadDynamicStiffness_det_of_flow  ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow
│  ├─ ⚙️ [DEF]  toThreeGenSMCharges             ➔ Outbound to: Axioms.Trajectory
│  ├─ ⬜ [TRIV] sm_accs_of_eq_three            
│  ├─ 🔥 [CORE] pmad_flow_spectrum_satisfies_sm_accs_coordinate_free  ➔ Outbound to: Axioms.Trajectory, Spectrum.SpectralScanConfig.freqAt, Dynamics.IsPmadFlow, Spectrum.resonanceScan, Vorticity.PhaseVorticityTensor, Spectrum.SpectralScanConfig, Dynamics.TimeAveragedStiffnessMatrix, Metrics.AttractorDimensionality, Spectrum.IsResonanceHit, Spectrum.SpectralScanConfig.
│  ├─ ⚙️ [DEF]  IsVorticityModeHiggsPlateau     ➔ Outbound to: Axioms.Trajectory, Dynamics.IsPmadFlow
│  ├─ ⚙️ [DEF]  pmadEmergentHiggsPotential      ➔ Outbound to: Vorticity.MacroscopicPhaseCurrent, Vorticity.PhaseVorticityTensor
│  ├─ 🔥 [CORE] pmad_vorticity_singlet_mode_derives_higgs_potential  ➔ Outbound to: Axioms.Trajectory, Renormalization.rg_flow_c_theorem_analog, Vorticity.PhaseVorticityTensor, Vorticity.MacroscopicPhaseCurrent, Metrics.AttractorDimensionality
│  ├─ 🔥 [CORE] vorticityModeHiggsPlateau_nonempty  ➔ Outbound to: Axioms.Trajectory, Metrics.SubspaceHyperAngle, Metrics.phaseNorm, Metrics.phaseInnerProduct, Metrics.CLVComplianceFloor
│  ├─ 🔥 [CORE] clv_inner_product_and_norm_gauge_reflection_invariant  ➔ Outbound to: Metrics.phaseNorm, Metrics.phaseInnerProduct
│  ├─ 🔥 [CORE] pmad_emergent_z6_stabilizer_of_four_dim_spectrum  ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  lorentzIdxToFin                 ➔ Outbound to: Vorticity.EmergentCoordinateMetricData
│  ├─ ⚙️ [DEF]  toPhyslibCoordinateMetric       ➔ Outbound to: Metrics.CLVComplianceFloor, Vorticity.EmergentCoordinateMetricData
│  ├─ 🔥 [CORE] pmad_flow_emergent_metric_physlib_bridge  ➔ Outbound to: Axioms.Trajectory, Metrics.SubspaceHyperAngle, Vorticity.MicroscaleStiffnessOp, Dynamics.IsAdmissibleAttractor, Vorticity.emergentCoordinateMetric_entrywise_bound, Dynamics.CovariantTangentSplitting, Metrics.CLVComplianceFloor, Vorticity.buildEmergentCoordinateMetricData
│  ├─ 🔥 [CORE] pmad_flow_emergent_metric_vacuum_einstein_and_kretschmann_flat  ➔ Outbound to: Axioms.Trajectory, Metrics.SubspaceHyperAngle, Vorticity.MicroscaleStiffnessOp, Dynamics.CovariantTangentSplitting, Vorticity.buildEmergentCoordinateMetricData
│  ├─ ⚙️ [DEF]  pmadSphericalDiag              
│  ├─ ⚙️ [DEF]  pmadSphericalCoordinateMetric   ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Metrics.CLVComplianceFloor, Vorticity.MicroscaleStiffnessOp
│  ├─ 🔥 [CORE] pmad_emergent_spherical_profile_recovers_upstream_schwarzschild  ➔ Outbound to: Axioms.Trajectory, Vorticity.vorticity_harmonic_and_gauss_flux_uniqueness, Vorticity.MicroscaleStiffnessOp, Vorticity.HarmonicElectroVorticityField, Dynamics.CovariantTangentSplitting, Metrics.CLVComplianceFloor
│  ├─ ⚙️ [DEF]  pmadUpstreamRNChart            
│  ├─ ⬜ [TRIV] pmadUpstreamRNChart_ricciComp_eq_zero 
│  ├─ 🔥 [CORE] pmadUpstreamRNChart_einsteinComp_eq_zero  ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity
│  ├─ 🔥 [CORE] pmad_emergent_rn_profile_recovers_upstream_rn  ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory, Vorticity.vorticity_harmonic_and_gauss_flux_uniqueness, Vorticity.MicroscaleStiffnessOp, Vorticity.HarmonicElectroVorticityField, Dynamics.CovariantTangentSplitting, Metrics.CLVComplianceFloor
│  ├─ 🔥 [CORE] pmad_emergent_rnds_profile_recovers_upstream_rnds_and_kretschmann  ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory, Vorticity.vorticity_harmonic_and_gauss_flux_uniqueness, Vorticity.MicroscaleStiffnessOp, Vorticity.HarmonicElectroVorticityField, Dynamics.CovariantTangentSplitting, Metrics.CLVComplianceFloor
│  ├─ ⚙️ [DEF]  pmadUpstreamSpheroidalRNChart   ➔ Outbound to: Vorticity.HarmonicElectroVorticityField
│  ├─ 🔥 [CORE] pmad_emergent_spheroidal_rn_recovers_upstream_spheroidal  ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory, Vorticity.vorticity_harmonic_and_gauss_flux_uniqueness, Vorticity.MicroscaleStiffnessOp, Vorticity.HarmonicElectroVorticityField, Dynamics.CovariantTangentSplitting, Metrics.CLVComplianceFloor
│  ├─ ⚙️ [DEF]  pmadIsotropicConformalMetric   
│  ├─ 🔥 [CORE] pmad_isotropic_conformal_preserves_null_cone_and_4d_scalar_curvature  ➔ Outbound to: Axioms.Trajectory, Metrics.CLVComplianceFloor, Dynamics.CovariantTangentSplitting, Vorticity.MicroscaleStiffnessOp
│  ├─ 🔥 [CORE] pmad_weak_field_stiffness_recovers_newtonian_and_tt_plane_wave  ➔ Outbound to: Axioms.Trajectory, Metrics.CLVComplianceFloor, Dynamics.CovariantTangentSplitting, Vorticity.MicroscaleStiffnessOp
│  ├─ ⚙️ [DEF]  chainCoupling                   ➔ Outbound to: Dynamics.KuramotoJacobian
│  ├─ 🔥 [CORE] kuramoto_jacobian_chain_eq_discrete_laplacian  ➔ Outbound to: Axioms.Trajectory, Dynamics.KuramotoJacobian, Dynamics.kuramoto_jacobian_on_gauge_orbit
│  ├─ ⬜ [TRIV] traveling_phase_wave_deriv     
│  ├─ 🔥 [CORE] symmetric_second_diff_tendsto_deriv2  ➔ Outbound to: Dynamics.KuramotoJacobian
│  ├─ 🔥 [CORE] kuramoto_chain_continuum_second_deriv_limit  ➔ Outbound to: Axioms.Trajectory, Dynamics.KuramotoJacobian
│  ├─ ⚙️ [DEF]  cubicLatticeCoupling3D          ➔ Outbound to: Dynamics.KuramotoJacobian
│  ├─ 🔥 [CORE] kuramoto_jacobian_3d_cubic_lattice_eq_discrete_laplacian  ➔ Outbound to: Axioms.Trajectory, Dynamics.KuramotoJacobian, Dynamics.kuramoto_jacobian_on_gauge_orbit
│  ├─ 🔥 [CORE] kuramoto_3d_lattice_continuum_spatialLaplacian_limit  ➔ Outbound to: Axioms.Trajectory, Dynamics.KuramotoJacobian, Vorticity.HarmonicElectroVorticityField
│  ├─ 🔥 [CORE] radial_spatialLaplacian_zero_derives_newtonian_potential  ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory, Vorticity.vorticity_harmonic_and_gauss_flux_uniqueness, Vorticity.HarmonicElectroVorticityField
│  ├─ 🔥 [CORE] pmad_emergent_spherical_laplacian_recovers_upstream_schwarzschild  ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory, Vorticity.MicroscaleStiffnessOp, Dynamics.CovariantTangentSplitting, Metrics.CLVComplianceFloor
│  ├─ ⬜ [TRIV] traveling_phase_wave_solves_minkowskiDalembertian 
│  ├─ 🔥 [CORE] planeWave_hComp_apply           ➔ Outbound to: Dynamics.KuramotoJacobian
│  ├─ 🔥 [CORE] pmad_kuramoto_lattice_derives_tt_gravitational_waves  ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory, Dynamics.KuramotoJacobian
│  ├─ ⚙️ [DEF]  graphLaplacianDensity           ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory
│  ├─ 🔥 [CORE] graphLaplacianDensity_sum_zero  ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory
│  ├─ 🔥 [CORE] pmad_occupation_density_derives_newtonian_poisson  ➔ Outbound to: Axioms.Trajectory, Renormalization.ContinuousAttractorDimensionality
│  ├─ ⚙️ [DEF]  sakharovInducedInverseNewton    ➔ Outbound to: Renormalization.ContinuousAttractorDimensionality
│  ├─ ⚙️ [DEF]  sakharovInducedEinsteinHilbertDensity  ➔ Outbound to: Renormalization.ContinuousAttractorDimensionality
│  ├─ 🔥 [CORE] pmad_sakharov_induced_gravity_from_spectral_action  ➔ Outbound to: Renormalization.ContinuousAttractorDimensionality, Renormalization.continuous_rg_flow_finite_monotonicity
│  ├─ 🔥 [CORE] pmad_traveling_conformal_wave_ricci_scalar_zero  ➔ Outbound to: Axioms.Trajectory, Metrics.CLVComplianceFloor, Dynamics.CovariantTangentSplitting, Vorticity.MicroscaleStiffnessOp
│  ├─ 🔥 [CORE] pmad_unified_emergent_gravity_from_phase_dynamics  ➔ Outbound to: Axioms.Trajectory, Dynamics.KuramotoJacobian, Vorticity.MicroscaleStiffnessOp, Dynamics.sheared_kuramoto_tangent_splitting, Renormalization.ContinuousAttractorDimensionality, Dynamics.CovariantTangentSplitting, Metrics.CLVComplianceFloor
│  ├─ 🔥 [CORE] pmad_unified_emergent_gravity_witness  ➔ Outbound to: Vorticity.MicroscaleStiffnessOp, Dynamics.sheared_kuramoto_tangent_splitting, Dynamics.shearedTrajectory, Dynamics.shearedCoupling, Renormalization.ContinuousAttractorDimensionality, Vorticity.PhaseVelocityGradient, Metrics.sheared_clv_compliance_floor_pos, Metrics.CLVComplianceFloor
└──────────────────────────────────────────────────────────────────────┘
```
</details>

---

## High Level Core Verified Architecture
The code tree is mapped inside the PMADLean/ library module to mirror the specific derivation pathways of the manuscript, emphasizing inter-module implication arrows:
1. Axioms.lean (Axioms A1–A4): Formally initializes the fundamental non-spatial function manifold background (PhaseState := N → ℝ). Certifies Axiom A2 (Attractor Determinism) by synthesizing the implicit Pi.topologicalSpace product topology natively over the function mapping space to guarantee uniform convergence under asymptotic long-time tracking filters (Tendsto).
2. Dynamics.lean (Equations 2, 20–24, & 75–77): Establishes the non-autonomous flow evolution equations driven by drive-locked quasienergies, phase-mediated coupling parameters, and bounded noise boundaries (\(\vert{}\xi_i(t)\vert{} \le B\)), alongside the tangent-space variational cocycle and Covariant Lyapunov Vector (CLV) subbundle splitting. Includes:
	• pmad_flow_converges_to_attractor & uniform_kuramoto_converges_to_attractor: Proves that any bound-compliant trajectory family is trapped within a closed coordinate bounding envelope, satisfying neighborhood filter convergence onto the synchronization gauge orbit.
	• KuramotoJacobian, TimeAveragedStiffnessMatrix, & IsVariationalSolution: Formalizes the instantaneous Jacobian \(J_{ij}(\phi, t) = \partial \dot{\phi}_i / \partial \phi_j\), the time-averaged stiffness operator \(C_{ij} = \kappa_{ij}\langle\cos(\phi_j - \phi_i)\rangle_T\), and the linearized variational flow \(\dot{v}(t) = J(\phi, t)v(t)\).
	• CovariantTangentSplitting, uniform_kuramoto_tangent_splitting, & kuramoto_attractor_carries_clv_splitting: Decomposes the tangent bundle along the synchronization gauge orbit into the neutral orbit tangent \(E^{c}\), trivial unstable subspace \(E^u = \bot\), and \((N-1)\)-dimensional transverse stable subspace \(E^{s}\), proving forward covariance and exponential norm contraction along \(E^{s}\) via kuramoto_gronwall_contraction.
	• global_phase_gauge_invariance: Rigorously proves that shifting all absolute coordinates uniformly by an arbitrary real translation constant (\(\phi \mapsto \phi + c\)) leaves the core differential flow structure perfectly invariant.
	• stability_under_bounded_perturbations: Verifies that an attractor configuration remains robustly stable (IsDynamicallyStable) under external perturbations when bounded beneath a negative Lyapunov exponent energy threshold (\(\lambda_{\max} < -\delta\)).
3. Metrics.lean (Equations 29, 47, 50, & 58): Machine-checks the Singularity Censorship Theorem (metric_singularity_censorship) and endogenizes the dynamic compliance floor \(\epsilon(t) = \alpha \cot \theta_{\mathrm{CLV}}(t)\) directly from the CLV subbundles in Dynamics.lean. Includes:
	• SubspaceHyperAngle & CLVComplianceFloor: Computes the principal hyper-angle \(\theta_{\mathrm{CLV}}(t)\) between split.E_s t and split.E_u t and drives ComplianceFloor α θ directly from the dynamical tangent-space splitting.
	• clv_compliance_floor_pos & clv_regularized_stiffness_diagonal_bound: Proves strict positivity of CLVComplianceFloor under sheared subbundles (\(0 < \theta_{\mathrm{CLV}}(t) < \pi / 2\)) and connects TimeAveragedStiffnessMatrix directly into EmergentComplianceMetric.
	• uniform_kuramoto_clv_orthogonal_compliance: Certifies the isotropic flat-space baseline (\(\theta_{\mathrm{CLV}} = \pi / 2\), \(\epsilon = 0\)) on the homogeneous synchronization attractor.
	• stiffness_from_overlap_functional: A re-coupled transport arrow linking synchronized trajectories from Probability.lean to sharp upper bounds on real phase stiffness channels.
	• coordinate_independence: Machine-checks that the phase velocity gradient fields are invariant under an index permutation (\(\sigma : N \simeq N\)), proving observables are independent of arbitrary geometric indexing.
	• compliance_metric_positivity & compliance_metric_diagonal_bound: Proves strict diagonal positive definiteness and entry-wise suppression of EmergentComplianceMetric for all \(\epsilon > 0\).
	• compliance_floor_monotonicity & compliance_floor_divergence_bounds: Proves that as stable and unstable pathways collapse (\(\theta \to 0\)), the compliance floor spikes monotonically and stays lower-bounded.
	• resonance_monotonicity, attractor_dimensionality_bounds, & thermodynamic_density_regularity_bound: Verifies monotonic resonance weighting, discrete spectral capacity bounds (\(0 \le D_A \le \vert{}N\vert{}\)), and finite trace compliance in the continuum limit (\(\vert{}N\vert{} \to \infty\)).
4. Probability.lean (Equations 5, 66, & 69): Codifies the complex continuous time-averaging over the unified phase-overlap functional \(\mathcal{O}_{ij}\) (PhaseOverlapFunctional) and the continuous volume contraction rate Λ(t) (PhaseSpaceContractionRate). Proves modulus behavior via overlap_limit_of_matched_noiseless_flow and includes uncoupled_flow_volume_conservation, bridging back to the dynamics core to verify phase volume conservation metrics under uncoupled baseline flows. Includes:
	• ResonantPhaseRegime, pmad_flow_noise_diff_bound, pmad_flow_overlap_intervalIntegrable, & born_rule_noise_degradation_of_regime: Bundles matched resonant flow hypotheses into a single reusable structure while deriving pairwise noise bounds (\(\vert{}\xi_t(i) - \xi_t(j)\vert{} \le 2B\)) and interval integrability directly from IsPmadFlow.
	• born_rule_resonance_limit & born_rule_derived_from_paper_dynamics: Extracts real projection profiles from the unified complex Phase Overlap space via MacroscopicBornProbability to prove that noiseless resonance recovers unitary Born-rule measurement statistics.
	• data_pipeline_discretization_bound: Resolves empirical sampling constraints by proving that a discrete 1D timeline array (TimeSeriesSample) mapping a continuous trajectory retains strict linear Lipschitz error bounds scaled by the temporal grid resolution Δ t.
5. Renormalization.lean (Equations 79–82): Formalizes the spectral trace dimensionality selection rule \(D_{A}\) as a non-local Wilsonian filtering kernel under variation of the continuous drive scale parameter \(\Omega \). Includes:
	• rg_flow_monotonicity, rg_flow_finite_monotonicity, & rg_flow_c_theorem_analog: Proves negative-definite RG flow monotonicity and discrete Zamolodchikov C-theorem dimensional compression across scale updates (\(\Omega_1 \le \Omega_2\)).
	• rg_flow_uv_bounds & rg_flow_ir_fixed_point: Verifies the UV baseline bounds and the infrared fixed-point collapse (\(D_A \to 0\) as \(\Omega \to \infty\)).
	• dynamics_to_renormalization_capacity_bound: Shows that stable attractor bounds from Dynamics.lean restrict the maximum fractal dimension of the space to the total finite node capacity (\(D_A \le \vert{}N\vert{}\)).
	• continuous_rg_flow_monotonicity & continuous_rg_flow_finite_monotonicity: Verifies continuous Lebesgue integral RG monotonicity over spectral densities \(\rho(\mu) \ge 0\).
6. Vorticity.lean (Equations 48, 49, 51, & 52): Formalizes Phase Vorticity \(\Omega _{ij}\) as the tensor curl of asymmetric macroscopic phase velocity gradients and synthesizes the regularized d-dimensional Kerr–Newman spacetime metric driven by the endogenous CLV compliance floor. Includes:
	• SynthesizedSpacetimeMetricDimCLV: Replaces static regularization with the endogenous CLVComplianceFloor α split t inside UnifiedMacroscopicSpacetimeMetricDim.
	• NoisyCensorshipRegime & pmad_micro_censorship_of_regime: Consolidates RG scale flow, substrate capacity, order-parameter lower bounds, Arnold-tongue trapping, and emergence envelopes into a single reusable regime record across noisy censorship and cluster-variety classification theorems.
	• pmad_clv_core_collapse_censorship: Constructively evaluates the matrix inverse under simultaneous stiffness and vorticity collapse (\(C = 0, \Omega_{\mathrm{tensor}} = 0\)) to prove entry-wise regularity bounded by \((\mathrm{CLVComplianceFloor}\ \alpha\ \mathrm{split}\ t)^{-1}\).
	• pmad_unification_censorship_dim_clv_alltime & pmad_micro_censorship_clv_noisy: Certifies all-time non-degeneracy of the endogenous compliance floor (ε(t) > 0) alongside global g₀₀ and noisy microscale metric bounds.
	• vorticity_tensor_antisymmetric, vorticity_tensor_magnitude_bound, vorticity_tensor_translational_invariance, & vorticity_tensor_gauge_invariance: Verifies anti-symmetry, coupling bounds, translational invariance, and discrete 2π gauge invariance of the vorticity tensor.
	• compliance_floor_prevents_spacetime_singularity & macroscopic_geodesic_completeness_invariant: Proves that a non-vanishing compliance floor (ε > 0) enforces finite bounds on macroscopic spacetime metric elements.
7. Incompleteness.lean (Equations 72–74): Formally maps out the open-system visible submanifold transformations under unresolved hidden-sector dissipation boundaries, verifying the limit properties when background interaction channels decouple via visible_submanifold_decoupling_limit.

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


