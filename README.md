# PMAD-lean: Formal Verification of Phase-Mediated Attractor Dynamics

[![Zenodo](https://zenodo.org/badge/DOI/10.5281/zenodo.18511169.svg)](https://doi.org/10.5281/zenodo.18511169)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0005--5585--0584-brightgreen)](https://orcid.org/0009-0005-5585-0584)
[![SSRN](https://img.shields.io/badge/SSRN-10.2139/ssrn.6837299-brightblue)](https://dx.doi.org/10.2139/ssrn.6837299)
[![iNSpire HEP](https://img.shields.io/badge/iNSpire%20HEP-3167050-brightred)](https://inspirehep.net/authors/3167050)


An open-source mathematical repository containing the formal machine-checked verification of **Phase-Mediated Attractor Dynamics (PMAD)**, coded and verified using the **Lean 4** interactive theorem prover and the **Mathlib** ecosystem (and compiling Physlib postulates)

This library codifies the theoretical foundations presented in the companion manuscript, demonstrating that classical metric spacetime geometry, emergent effective force fields, and quantum measurement statistics (the Born rule) arise natively as reductions of non-autonomous phase-space attractor selection rather than fundamental postulates.

## Repository Status
* **Toolchain Snapshot:** `v4.36.0` (Aligned with Mathlib's modular infrastructure)
* **Compilation Status:** 100% Successful Pass (`11,852 jobs built clean`)
* **Logical Cloture:** Fully mathematically closed without placeholders (`sorry`-free core)

## Automated Kernel Smuggling & Axiom Audit (`scripts/audit_smuggling.lean`)

To verify axiom transparency and separate pure dynamical/algebraic derivations from explicit cross-theory constitutive bridge equalities (linking PMAD operators to `Physlib` and `PhyslibAlpha`), the repository includes a kernel-level Lean 4 metaprogramming audit across all 10 modules (`lake env lean scripts/audit_smuggling.lean`):

| Audit Layer | Metric | Count | Notes |
|---|---|---:|---|
| **Kernel `Expr` Audit** | Non-generated theorems audited | **265** | Across all 10 `PMADLean` modules (excluding projections & `sizeOf` lemmas) |
| **Kernel `Expr` Audit** | Pure derivations (`0` bridge eqs / axioms) | **230** | **86.8%** of theorems require no constitutive equality hypotheses |
| **Kernel `Expr` Audit** | `[ACTIVE_CONSTITUTIVE_EQ]` hypotheses | **34** | Explicit interface equalities (`MicroscaleStiffnessOp`, `AmplitudeWeight`, etc.) |
| **Kernel `Expr` Audit** | `[LEGACY_CONSTITUTIVE_EQ]` hypotheses | **3** | Early `Vorticity.lean` scaffolding superseded by `PhyslibBridge.lean` |
| **Kernel `Expr` Audit** | `[KERNEL_UNUSED]` hypotheses | **8** | Includes `_`-prefixed regime context binders |
| **Kernel Axiom Audit** | Non-standard / custom axioms | **0** | `Lean.collectAxioms` confirms only `propext`, `Classical.choice`, `Quot.sound` |
| **Source AST Audit** | Total `Prop` hypotheses inspected | **556** | `530` directly used, `0` `UNUSED_CANDIDATE`, `284` referenced cross-file |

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
│  ├─ 🔥 [CORE] kuramoto_flow_converges_to_attractor  ➔ Outbound to: Axioms.PhaseState, Axioms.AttractorSet, Axioms.Trajectory
│  ├─ 🔥 [CORE] kuramoto_sync_flow_converges_to_attractor  ➔ Outbound to: Axioms.PhaseState, Axioms.AttractorSet
│  ├─ ⬜ [TRIV] jordan_ineq_nonneg             
│  ├─ 🔥 [CORE] kuramoto_gauge_orbit_forward_invariant  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] kuramoto_attractor_carries_clv_splitting  ➔ Outbound to: Axioms.Trajectory
│  ├─ ⬜ [TRIV] jordan_signed_mul_sin          
│  ├─ 🔥 [CORE] uniform_kuramoto_detuning_to_dissipation  ➔ Outbound to: Axioms.UbiquitousResonance, Axioms.Trajectory
│  ├─ 🔥 [CORE] resonant_kuramoto_detuning_to_dissipation  ➔ Outbound to: Axioms.UbiquitousResonance, Axioms.Trajectory
│  ├─ 🔥 [CORE] tubular_gauge_attractor_of_contraction  ➔ Outbound to: Axioms.PhaseState, Axioms.AttractorSet, Axioms.Trajectory
│  ├─ 🔥 [CORE] pmad_flow_converges_to_attractor  ➔ Outbound to: Axioms.PhaseState, Axioms.AttractorSet, Axioms.Trajectory
│  ├─ 🔥 [CORE] pmad_flow_attractor_and_clv_splitting  ➔ Outbound to: Axioms.PhaseState, Axioms.AttractorSet, Axioms.Trajectory
│  ├─ 🔥 [CORE] uniform_kuramoto_converges_to_attractor  ➔ Outbound to: Axioms.PhaseState, Axioms.AttractorSet, Axioms.UbiquitousResonance
│  ├─ 🔥 [CORE] resonant_kuramoto_converges_to_attractor  ➔ Outbound to: Axioms.PhaseState, Axioms.AttractorSet, Axioms.UbiquitousResonance
│  ├─ 🔥 [CORE] kuramoto_strong_coupling_limit_to_pmad_attractor  ➔ Outbound to: Axioms.PhaseState, Axioms.AttractorSet, Axioms.UbiquitousResonance, Axioms.Trajectory
│  ├─ 🔥 [CORE] global_phase_gauge_invariance   ➔ Outbound to: Axioms.Trajectory
│  ├─ ⬜ [TRIV] stability_under_bounded_perturbations 
│  ├─ ⬜ [TRIV] eventually_sign_preserved_of_tendsto 
│  ├─ ⬜ [TRIV] cell_mutation_scale_bounds     
│  ├─ 🔥 [CORE] laurent_shielded_mutation_invariant  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] cluster_flow_converges_to_attractor  ➔ Outbound to: Axioms.PhaseState, Axioms.AttractorSet, Axioms.Trajectory
└──────────────────────────────────────────────────────────────────────┘
```
</details>

```text
       │
       ▼ [Cross-Module Dependency Pipeline]
```
### 📦 Probability.lean (Born Rule & Bounds)
<details open>
<summary><b>View Module Elements (22 items)</b></summary>

```text
┌─── [Probability.lean] ──────────────────────────────────────────────────┐
│  ├─ ⚙️ [DEF]  PhaseOrderParameter             ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  PhaseOverlapFunctional          ➔ Outbound to: Dynamics.IsPmadFlow, Axioms.Trajectory
│  ├─ ⚙️ [DEF]  PhaseSpaceContractionRate       ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  MacroscopicBornProbability      ➔ Outbound to: Dynamics.IsPmadFlow, Axioms.Trajectory
│  ├─ ⚙️ [DEF]  AmplitudeWeight                
│  ├─ ⚙️ [DEF]  TimeSeriesSample               
│  ├─ ⚙️ [DEF]  IsInArnoldTongue                ➔ Outbound to: Dynamics.IsPmadFlow, Axioms.Trajectory
│  ├─ ⚙️ [DEF]  ResonantPhaseRegime             ➔ Outbound to: Dynamics.IsPmadFlow, Axioms.Trajectory
│  ├─ 🔥 [CORE] phase_order_parameter_bounds_constructive  ➔ Outbound to: Dynamics.IsPmadFlow, Axioms.Trajectory
│  ├─ 🔥 [CORE] overlap_limit_of_matched_noiseless_flow  ➔ Outbound to: Dynamics.IsPmadFlow, Axioms.Trajectory
│  ├─ 🔥 [CORE] uncoupled_flow_volume_conservation  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] born_rule_resonance_limit       ➔ Outbound to: Dynamics.IsPmadFlow, Axioms.Trajectory
│  ├─ 🔥 [CORE] born_rule_derived_from_paper_dynamics  ➔ Outbound to: Dynamics.IsPmadFlow, Axioms.Trajectory
│  ├─ 🔥 [CORE] born_rule_general_weighted_limit  ➔ Outbound to: Dynamics.IsPmadFlow, Axioms.Trajectory
│  ├─ 🔥 [CORE] born_rule_bounded_noise_concentration  ➔ Outbound to: Dynamics.IsPmadFlow, Axioms.Trajectory
│  ├─ 🔥 [CORE] derive_ftc_evolution            ➔ Outbound to: Dynamics.IsPmadFlow, Axioms.Trajectory
│  ├─ 🔥 [CORE] pmad_flow_noise_diff_bound      ➔ Outbound to: Dynamics.IsPmadFlow, Axioms.Trajectory
│  ├─ 🔥 [CORE] pmad_flow_overlap_intervalIntegrable  ➔ Outbound to: Dynamics.IsPmadFlow, Axioms.Trajectory
│  ├─ 🔥 [CORE] born_rule_noise_degradation_bound_derive_ftc_evolution  ➔ Outbound to: Dynamics.kuramoto_gauge_orbit_forward_invariant, Dynamics.IsPmadFlow, Dynamics.pmad_flow_converges_to_attractor, Axioms.Trajectory
│  ├─ 🔥 [CORE] born_rule_off_diagonal_coupling_drift_bound  ➔ Outbound to: Dynamics.IsPmadFlow, Axioms.Trajectory
│  ├─ 🔥 [CORE] born_rule_noise_degradation_of_regime  ➔ Outbound to: Axioms.Trajectory
│  ├─ ⬜ [TRIV] data_pipeline_discretization_bound 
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
│  ├─ ⚙️ [DEF]  SubspaceHyperAngle              ➔ Outbound to: Dynamics.CovariantTangentSplitting, Axioms.Trajectory
│  ├─ ⚙️ [DEF]  CLVComplianceFloor              ➔ Outbound to: Dynamics.CovariantTangentSplitting, Axioms.Trajectory
│  ├─ ⚙️ [DEF]  NormalizedMetricTraceDensity   
│  ├─ ⚙️ [DEF]  DynamicSpatialAdjacency        
│  ├─ ⚙️ [DEF]  ClusterTranscendenceDegree     
│  ├─ 🔥 [CORE] resonance_monotonicity          ➔ Outbound to: Axioms.UbiquitousResonance
│  ├─ ⬜ [TRIV] spatial_locality_collapse      
│  ├─ ⬜ [TRIV] metric_singularity_censorship  
│  ├─ 🔥 [CORE] stiffness_from_overlap_functional  ➔ Outbound to: Probability.PhaseOverlapFunctional, Dynamics.IsPmadFlow, Axioms.Trajectory
│  ├─ ⬜ [TRIV] compliance_metric_diagonal_bound 
│  ├─ 🔥 [CORE] vorticity_tensor_magnitude_bound  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] vorticity_tensor_translational_invariance  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] vorticity_tensor_gauge_invariance  ➔ Outbound to: Axioms.Trajectory
│  ├─ ⬜ [TRIV] compliance_floor_monotonicity  
│  ├─ ⬜ [TRIV] compliance_floor_divergence_bounds 
│  ├─ 🔥 [CORE] uniform_kuramoto_clv_orthogonal_compliance  ➔ Outbound to: Dynamics.IsPmadFlow, Dynamics.uniform_kuramoto_tangent_splitting, Axioms.Trajectory
│  ├─ 🔥 [CORE] clv_compliance_floor_pos        ➔ Outbound to: Dynamics.TimeAveragedStiffnessMatrix, Dynamics.CovariantTangentSplitting, Axioms.Trajectory
│  ├─ 🔥 [CORE] clv_regularized_stiffness_diagonal_bound  ➔ Outbound to: Dynamics.shearedTrajectory, Axioms.Trajectory, Dynamics.TimeAveragedStiffnessMatrix, Dynamics.CovariantTangentSplitting, Dynamics.sheared_kuramoto_tangent_splitting, Dynamics.IsPmadFlow
│  ├─ 🔥 [CORE] sheared_clv_compliance_floor_pos  ➔ Outbound to: Dynamics.shearedUnstableVec, Dynamics.shearedStableVec, Dynamics.sheared_kuramoto_tangent_splitting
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
│  ├─ 🔥 [CORE] dynamics_to_renormalization_capacity_bound  ➔ Outbound to: Metrics.AttractorDimensionality, Dynamics.IsAdmissibleAttractor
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
<summary><b>View Module Elements (98 items)</b></summary>

```text
┌─── [Vorticity.lean] ──────────────────────────────────────────────────┐
│  ├─ ⚙️ [DEF]  MacroscopicPhaseCurrent        
│  ├─ ⚙️ [DEF]  PhaseVelocityGradient           ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  PhaseVorticityTensor            ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  UnifiedMacroscopicSpacetimeMetricDim 
│  ├─ ⚙️ [DEF]  LocalFrameDraggingVector        ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  FrameDraggingMetricComponent   
│  ├─ ⚙️ [DEF]  UnifiedMacroscopicSpacetimeMetric 
│  ├─ ⚙️ [DEF]  SynthesizedSpacetimeMetric1     ➔ Outbound to: Axioms.Trajectory, Metrics.AttractorDimensionality, Dynamics.ClusterSeed, Dynamics.PhaseSpaceOccupationDensity, Probability.PhaseOrderParameter
│  ├─ ⚙️ [DEF]  SynthesizedSpacetimeMetricDim   ➔ Outbound to: Metrics.CLVComplianceFloor, Axioms.Trajectory, Metrics.AttractorDimensionality, Dynamics.PhaseSpaceOccupationDensity, Metrics.SubspaceHyperAngle, Probability.PhaseOrderParameter
│  ├─ ⚙️ [DEF]  SynthesizedSpacetimeMetricDimCLV  ➔ Outbound to: Metrics.CLVComplianceFloor, Axioms.Trajectory, Metrics.AttractorDimensionality, Dynamics.PhaseSpaceOccupationDensity, Probability.PhaseOrderParameter, Dynamics.CovariantTangentSplitting
│  ├─ ⚙️ [DEF]  TransportArrow                 
│  ├─ ⚙️ [DEF]  PureMicroscaleMetric            ➔ Outbound to: Dynamics.ClusterSeed, Axioms.Trajectory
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
│  ├─ ⚙️ [DEF]  NoisyCensorshipRegime           ➔ Outbound to: Probability.PhaseOverlapFunctional, Axioms.Trajectory, Dynamics.PhaseSpaceOccupationDensity, Probability.PhaseOrderParameter, Probability.IsInArnoldTongue, Dynamics.IsPmadFlow
│  ├─ 🔥 [CORE] vorticity_tensor_antisymmetric  ➔ Outbound to: Axioms.Trajectory
│  ├─ ⬜ [TRIV] compliance_floor_prevents_spacetime_singularity 
│  ├─ 🔥 [CORE] pmad_unification_censorship     ➔ Outbound to: Axioms.Trajectory, Dynamics.PhaseSpaceOccupationDensity, Dynamics.ClusterSeed, Dynamics.IsAdmissibleAttractor, Probability.PhaseOrderParameter
│  ├─ 🔥 [CORE] pmad_unification_censorship_dim  ➔ Outbound to: Probability.PhaseOrderParameter, Dynamics.PhaseSpaceOccupationDensity, Dynamics.IsAdmissibleAttractor, Axioms.Trajectory
│  ├─ 🔥 [CORE] phase_space_occupation_density_sum_bound  ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Dynamics.PhaseFlowDerivative, Axioms.Trajectory
│  ├─ 🔥 [CORE] pmad_unification_censorship_dim_alltime  ➔ Outbound to: Metrics.CLVComplianceFloor, Axioms.Trajectory, Dynamics.PhaseSpaceOccupationDensity, Probability.PhaseOrderParameter, Metrics.clv_compliance_floor_pos
│  ├─ 🔥 [CORE] pmad_clv_core_collapse_censorship  ➔ Outbound to: Metrics.CLVComplianceFloor, Axioms.Trajectory, Metrics.SubspaceHyperAngle, Dynamics.CovariantTangentSplitting, Metrics.clv_compliance_floor_pos
│  ├─ 🔥 [CORE] pmad_unification_censorship_dim_clv_alltime  ➔ Outbound to: Metrics.CLVComplianceFloor, Axioms.Trajectory, Dynamics.PhaseSpaceOccupationDensity, Metrics.SubspaceHyperAngle, Probability.PhaseOrderParameter, Dynamics.CovariantTangentSplitting, Metrics.clv_compliance_floor_pos
│  ├─ ⬜ [TRIV] matrix_grid_double_sum_bound   
│  ├─ ⬜ [TRIV] complex_norm_from_real_bound   
│  ├─ 🔥 [CORE] phase_overlap_locked_time_collapse  ➔ Outbound to: Probability.PhaseOverlapFunctional, Dynamics.IsPmadFlow, Probability.born_rule_noise_degradation_bound_derive_ftc_evolution, Axioms.Trajectory
│  ├─ 🔥 [CORE] complex_norm_error_bound_single_slot  ➔ Outbound to: Probability.PhaseOverlapFunctional, Axioms.Trajectory, Probability.ResonantPhaseRegime, Probability.AmplitudeWeight, Probability.born_rule_noise_degradation_of_regime
│  ├─ 🔥 [CORE] complex_norm_error_bound_matrix_grid  ➔ Outbound to: Probability.PhaseOverlapFunctional, Probability.ResonantPhaseRegime, Axioms.Trajectory, Probability.AmplitudeWeight
│  ├─ 🔥 [CORE] derive_order_parameter_handshake_from_dynamics  ➔ Outbound to: Probability.PhaseOverlapFunctional, Axioms.Trajectory, Probability.ResonantPhaseRegime, Dynamics.PhaseSpaceOccupationDensity, Probability.AmplitudeWeight, Probability.PhaseOrderParameter
│  ├─ 🔥 [CORE] derive_arnold_tongue_emergence_identity  ➔ Outbound to: Probability.PhaseOverlapFunctional, Axioms.Trajectory, Dynamics.PhaseSpaceOccupationDensity, Probability.PhaseOrderParameter, Probability.IsInArnoldTongue, Dynamics.IsPmadFlow
│  ├─ 🔥 [CORE] pmad_micro_censorship_alltime   ➔ Outbound to: Probability.PhaseOverlapFunctional, Axioms.Trajectory, Probability.ResonantPhaseRegime, Dynamics.PhaseSpaceOccupationDensity, Probability.AmplitudeWeight, Probability.PhaseOrderParameter, Probability.IsInArnoldTongue
│  ├─ 🔥 [CORE] pmad_micro_censorship_of_regime  ➔ Outbound to: Axioms.Trajectory, Dynamics.PhaseSpaceOccupationDensity, Metrics.AttractorDimensionality, Dynamics.IsAdmissibleAttractor, Probability.PhaseOrderParameter, Renormalization.rg_flow_finite_monotonicity, Renormalization.dynamics_to_renormalization_capacity_bound
│  ├─ ⚙️ [DEF]  MicroscaleStiffnessOp           ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  MicroscaleVorticityOp           ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  QuadraticVorticityTransport     ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  CoordinateFreeComplianceOp      ➔ Outbound to: Dynamics.CovariantTangentSplitting, Metrics.CLVComplianceFloor, Axioms.Trajectory
│  ├─ 🔥 [CORE] microscaleVorticityOp_transpose  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] quadraticVorticityTransport_eq_transpose_mul  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] microscaleStiffnessOp_isSymm    ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] complianceOp_posDef             ➔ Outbound to: Metrics.CLVComplianceFloor, Axioms.Trajectory, Metrics.SubspaceHyperAngle, Dynamics.CovariantTangentSplitting, Metrics.clv_compliance_floor_pos
│  ├─ ⚙️ [DEF]  EmergentCoordinateMetricData   
│  ├─ ⚙️ [DEF]  buildEmergentCoordinateMetricData  ➔ Outbound to: Dynamics.CovariantTangentSplitting, Metrics.SubspaceHyperAngle, Axioms.Trajectory
│  ├─ 🔥 [CORE] emergentCoordinateMetric_entrywise_bound  ➔ Outbound to: Metrics.CLVComplianceFloor, Axioms.Trajectory, Metrics.SubspaceHyperAngle, Dynamics.IsAdmissibleAttractor, Dynamics.CovariantTangentSplitting, Metrics.clv_compliance_floor_pos
│  ├─ 🔥 [CORE] pmad_micro_censorship_clv_noisy  ➔ Outbound to: Metrics.CLVComplianceFloor, Axioms.Trajectory, Metrics.AttractorDimensionality, Metrics.SubspaceHyperAngle, Dynamics.IsAdmissibleAttractor, Dynamics.CovariantTangentSplitting, Metrics.clv_compliance_floor_pos
│  ├─ ⬜ [TRIV] macroscopic_geodesic_completeness_invariant 
│  ├─ ⬜ [TRIV] eventually_sign_preserved_of_tendsto 
│  ├─ ⬜ [TRIV] eventually_neg_sign_preserved_of_tendsto 
│  ├─ 🔥 [CORE] vorticity_tensor_limit_bridges_cluster_seed  ➔ Outbound to: Dynamics.ClusterSeed, Axioms.Trajectory
│  ├─ 🔥 [CORE] total_vorticity_sum_zero        ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  HarmonicElectroVorticityField   ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory
│  ├─ 🔥 [CORE] vorticity_harmonic_and_gauss_flux_uniqueness  ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory
│  ├─ 🔥 [CORE] vorticity_to_cluster_sign_bridge  ➔ Outbound to: Probability.PhaseOverlapFunctional, Dynamics.IsPmadFlow, Dynamics.ClusterSeed, Axioms.Trajectory
│  ├─ 🔥 [CORE] derived_vorticity_to_cluster_bridge  ➔ Outbound to: Axioms.Trajectory, Probability.ResonantPhaseRegime, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Probability.born_rule_noise_degradation_of_regime, Probability.MacroscopicBornProbability
│  ├─ 🔥 [CORE] derived_vorticity_to_cluster_sign_bridge  ➔ Outbound to: Axioms.Trajectory, Probability.ResonantPhaseRegime, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Probability.MacroscopicBornProbability
│  ├─ 🔥 [CORE] pmad_uniform_positive_channel_implies_seed_positive  ➔ Outbound to: Axioms.Trajectory, Probability.ResonantPhaseRegime, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Probability.MacroscopicBornProbability
│  ├─ 🔥 [CORE] pmad_realizes_local_acyclic_channel  ➔ Outbound to: Axioms.Trajectory, Probability.ResonantPhaseRegime, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Probability.MacroscopicBornProbability, Dynamics.IsLocallyAcyclicAt
│  ├─ 🔥 [CORE] pmad_realizes_mutation_scale_bound  ➔ Outbound to: Dynamics.mutate_seed, Axioms.Trajectory, Probability.ResonantPhaseRegime, Dynamics.ClusterSeed, Dynamics.cell_mutation_scale_bounds, Probability.AmplitudeWeight, Probability.MacroscopicBornProbability, Dynamics.IsLocallyAcyclicAt
│  ├─ 🔥 [CORE] mutate_seed_of_positive_positive  ➔ Outbound to: Dynamics.ClusterSeed, Dynamics.mutate_seed
│  ├─ 🔥 [CORE] pmad_realizes_mutation_increment  ➔ Outbound to: Dynamics.mutate_seed, Axioms.Trajectory, Probability.ResonantPhaseRegime, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Probability.MacroscopicBornProbability, Dynamics.IsLocallyAcyclicAt
│  ├─ ⬜ [TRIV] tendsto_mutate_matrix_real     
│  ├─ 🔥 [CORE] tendsto_mutate_matrix_real_seq  ➔ Outbound to: Dynamics.ClusterSeed
│  ├─ 🔥 [CORE] mutate_matrix_real_seq_cast     ➔ Outbound to: Dynamics.ClusterSeed, Dynamics.mutate_seed
│  ├─ 🔥 [CORE] mutation_seq_limit_transport    ➔ Outbound to: Dynamics.ClusterSeed
│  ├─ 🔥 [CORE] eventual_sign_along_path        ➔ Outbound to: Dynamics.ClusterSeed
│  ├─ 🔥 [CORE] pmad_realizes_eventual_sign_along_path  ➔ Outbound to: Axioms.Trajectory, Probability.ResonantPhaseRegime, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Probability.MacroscopicBornProbability
│  ├─ ⬜ [TRIV] tendsto_mutate_c_matrix_real   
│  ├─ ⬜ [TRIV] tendsto_mutate_c_matrix_real_seq 
│  ├─ ⬜ [TRIV] pmad_c_vector_sign_coherence_obstruction 
│  ├─ ⬜ [TRIV] extended_mutation_seq_limit_transport 
│  ├─ ⬜ [TRIV] tendsto_mutate_g_matrix_real   
│  ├─ ⬜ [TRIV] extended_g_matrix_seq_limit_transport_helper 
│  ├─ ⬜ [TRIV] extended_g_matrix_seq_limit_transport 
│  ├─ 🔥 [CORE] pmad_drives_extended_g_matrix_transport  ➔ Outbound to: Axioms.Trajectory, Probability.ResonantPhaseRegime, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Probability.MacroscopicBornProbability
│  ├─ ⬜ [TRIV] evaluate_chart_path_eq_mutate_joint_seq 
│  ├─ 🔥 [CORE] pmad_realizes_exchange_graph_morphism  ➔ Outbound to: Axioms.Trajectory, Probability.ResonantPhaseRegime, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Probability.MacroscopicBornProbability
│  ├─ ⬜ [TRIV] evaluate_chart_path_generalized 
│  ├─ ⬜ [TRIV] quasienergy_sideband_invariance_under_mutation 
│  ├─ 🔥 [CORE] pmad_morphism_respects_path_concatenation  ➔ Outbound to: Axioms.Trajectory, Probability.ResonantPhaseRegime, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Probability.MacroscopicBornProbability
│  ├─ ⬜ [TRIV] macro_current_invariant_under_mutation 
│  ├─ 🔥 [CORE] mutation_attractor_recurrent_intersection  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] variety_invariant_is_sufficient_classification  ➔ Outbound to: Dynamics.ClusterSeed, Axioms.Trajectory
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
│  ├─ 🔥 [CORE] hidden_sector_backaction_invariant  ➔ Outbound to: Axioms.AttractorSet, Dynamics.mutate_seed, Axioms.Trajectory, Dynamics.ClusterSeed, Axioms.IsDynamicallyStable, Axioms.PhaseState
│  ├─ 🔥 [CORE] mutation_preserves_metric_regularity  ➔ Outbound to: Dynamics.ClusterSeed, Dynamics.mutate_seed
│  ├─ 🔥 [CORE] attractor_trajectory_to_metric_link  ➔ Outbound to: Axioms.AttractorSet, Axioms.Trajectory, Probability.ResonantPhaseRegime, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Axioms.IsDynamicallyStable, Probability.born_rule_noise_degradation_of_regime, Axioms.PhaseState, Probability.MacroscopicBornProbability, Dynamics.IsPmadFlow
│  ├─ 🔥 [CORE] closed_loop_metric_backaction_fixed_point  ➔ Outbound to: Axioms.AttractorSet, Dynamics.IsLaurentShielded, Axioms.Trajectory, Probability.ResonantPhaseRegime, Dynamics.ClusterSeed, Probability.AmplitudeWeight, Probability.born_rule_noise_degradation_of_regime, Dynamics.IsClassOneStable, Axioms.PhaseState, Dynamics.cluster_flow_converges_to_attractor, Dynamics.IsPmadFlow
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
│  ├─ 🔥 [CORE] no_resonances_above_cutoff      ➔ Outbound to: Metrics.EmergentComplianceMetric, Metrics.CLVComplianceFloor
│  ├─ 🔥 [CORE] dynamic_stiffness_compliance_bound  ➔ Outbound to: Metrics.compliance_metric_diagonal_bound, Metrics.EmergentComplianceMetric
│  ├─ 🔥 [CORE] normalizedModeOverlap_comm      ➔ Outbound to: Metrics.phaseInnerProduct, Metrics.phaseNorm
│  ├─ 🔥 [CORE] normalizedModeOverlap_nonneg    ➔ Outbound to: Metrics.phaseInnerProduct
│  ├─ 🔥 [CORE] orthogonal_modes_decouple       ➔ Outbound to: Axioms.UbiquitousResonance, Metrics.phaseInnerProduct
│  ├─ 🔥 [CORE] cross_dimensional_resonance_modulation  ➔ Outbound to: Incompleteness.EmergentEffectiveForce, Metrics.DynamicSpatialAdjacency, Incompleteness.VisibleSubmanifoldEvolution, Incompleteness.resonance_modulation_of_manifold_evolution, Axioms.UbiquitousResonance
│  ├─ 🔥 [CORE] visible_sector_spectral_decoupling  ➔ Outbound to: Incompleteness.VisibleSubmanifoldEvolution, Incompleteness.EmergentEffectiveForce, Incompleteness.visible_submanifold_decoupling_limit
└──────────────────────────────────────────────────────────────────────┘
```
</details>

```text
       │
       ▼ [Cross-Module Dependency Pipeline]
```
### 📦 Test.lean (spiral-vm runtime example)
<details open>
<summary><b>View Module Elements (17 items)</b></summary>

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
│  ├─ 🔥 [CORE] spiral_shor_like_subexponential_bound  ➔ Outbound to: Probability.TimeSeriesSample, Dynamics.IsPmadFlow
│  ├─ 🔥 [CORE] pmad_trajectory_discretization_bridge  ➔ Outbound to: Dynamics.IsPmadFlow, Probability.data_pipeline_discretization_bound, Probability.TimeSeriesSample, Axioms.Trajectory
│  ├─ 🔥 [CORE] pmad_rg_attractor_convergence_time  ➔ Outbound to: Axioms.Trajectory, Metrics.AttractorDimensionality, Dynamics.pmad_flow_converges_to_attractor, Renormalization.rg_flow_c_theorem_analog, Dynamics.IsAdmissibleAttractor, Renormalization.dynamics_to_renormalization_capacity_bound, Dynamics.IsPmadFlow
│  ├─ 🔥 [CORE] gradient_descent_runtime_linearity  ➔ Outbound to: Metrics.AttractorDimensionality, Renormalization.rg_flow_c_theorem_analog
│  ├─ 🔥 [CORE] dual_tone_attractor_smoothing   ➔ Outbound to: Metrics.AttractorDimensionality, Renormalization.rg_flow_c_theorem_analog
│  ├─ ⬜ [TRIV] mean_field_velocity_bounded    
│  ├─ ⬜ [TRIV] global_non_linear_lattice_convergence 
│  ├─ 🔥 [CORE] stochastic_gradient_linearity   ➔ Outbound to: Axioms.Trajectory, Probability.ResonantPhaseRegime, Probability.AmplitudeWeight, Probability.born_rule_noise_degradation_of_regime, Probability.MacroscopicBornProbability
└──────────────────────────────────────────────────────────────────────┘
```
</details>

```text
       │
       ▼ [Cross-Module Dependency Pipeline]
```
### 📦 PhyslibBridge.lean (Show equivalence with Physlib)
<details open>
<summary><b>View Module Elements (142 items)</b></summary>

```text
┌─── [PhyslibBridge.lean] ──────────────────────────────────────────────────┐
│  ├─ ⚙️ [DEF]  K0                             
│  ├─ ⚙️ [DEF]  K1                             
│  ├─ ⚙️ [DEF]  bundledPmadPhaseDampingChannel 
│  ├─ ⚙️ [DEF]  nodalFlux                       ➔ Outbound to: Vorticity.PhaseVorticityTensor, Axioms.Trajectory
│  ├─ ⚙️ [DEF]  posSector                       ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  simplexFrustration              ➔ Outbound to: Spectrum.resonanceScan
│  ├─ ⚙️ [DEF]  RealizedBySpectralScan          ➔ Outbound to: Vorticity.PhaseVorticityTensor, Spectrum.resonanceScan, Spectrum.SpectralScanConfig
│  ├─ ⚙️ [DEF]  vorticityUpperChannels4         ➔ Outbound to: Dynamics.TimeAveragedStiffnessMatrix
│  ├─ ⚙️ [DEF]  pmadDynamicStiffness            ➔ Outbound to: Dynamics.TimeAveragedStiffnessMatrix, Vorticity.PhaseVorticityTensor, Axioms.Trajectory
│  ├─ ⚙️ [DEF]  derivedWinding                  ➔ Outbound to: Vorticity.PhaseVorticityTensor, Axioms.Trajectory
│  ├─ ⚙️ [DEF]  activeVorticityChannels         ➔ Outbound to: Vorticity.PhaseVorticityTensor, Axioms.Trajectory
│  ├─ ⚙️ [DEF]  kuramotoWeightedTorque          ➔ Outbound to: Dynamics.IsPmadFlow
│  ├─ ⚙️ [DEF]  IsPmadFlowSubbundlePlateau      ➔ Outbound to: Dynamics.IsPmadFlow, Axioms.Trajectory
│  ├─ ⬜ [TRIV] kuramotoWeightedTorque_bound_of_plateau 
│  ├─ ⬜ [TRIV] kuramotoWeightedTorque_taylor5_bound 
│  ├─ ⬜ [TRIV] pmad_flow_subbundle_plateau_derives_linear_balance 
│  ├─ ⬜ [TRIV] pmad_flow_subbundle_plateau_derives_cubic_balance 
│  ├─ ⚙️ [DEF]  weakSector                      ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  ChiralSubbundleProfile         
│  ├─ ⚙️ [DEF]  ChiralSubbundleProfile.multipletWeight 
│  ├─ ⚙️ [DEF]  ChiralSubbundleProfile.colorWeight 
│  ├─ ⚙️ [DEF]  ChiralSubbundleProfile.weakWeight 
│  ├─ ⚙️ [DEF]  inColorCoupling                 ➔ Outbound to: Vorticity.PhaseVorticityTensor, Axioms.Trajectory
│  ├─ ⚙️ [DEF]  inWeakCoupling                  ➔ Outbound to: Vorticity.PhaseVorticityTensor, Axioms.Trajectory
│  ├─ ⚙️ [DEF]  vorticityChiralProfile          ➔ Outbound to: Vorticity.PhaseVorticityTensor, Axioms.Trajectory
│  ├─ ⚙️ [DEF]  ChiralSubbundleProfile.algebraicMixedWeight  ➔ Outbound to: Vorticity.PhaseVorticityTensor, Axioms.Trajectory
│  ├─ ⚙️ [DEF]  demoSpec                        ➔ Outbound to: Vorticity.PhaseVorticityTensor
│  ├─ ⚙️ [DEF]  demoCoupling5                  
│  ├─ ⚙️ [DEF]  demoCoupling4                  
│  ├─ ⚙️ [DEF]  demoChannels                   
│  ├─ ⚙️ [DEF]  demoActiveSet                  
│  ├─ 🔥 [CORE] minimal_simplex_partition_is_three_two  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] posSector_card_eq_three_of_minimal_frustration  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] generation_count_locked_to_three  ➔ Outbound to: Vorticity.PhaseVorticityTensor, Axioms.Trajectory
│  ├─ 🔥 [CORE] phaseVorticityTensor_diag_zero  ➔ Outbound to: Vorticity.PhaseVorticityTensor, Axioms.Trajectory
│  ├─ 🔥 [CORE] phaseVorticityTensor_determined_by_upper4  ➔ Outbound to: Vorticity.PhaseVorticityTensor, Axioms.Trajectory
│  ├─ 🔥 [CORE] activeVorticityChannels_card_bounds  ➔ Outbound to: Dynamics.IsPmadFlow, Vorticity.PhaseVorticityTensor, Axioms.Trajectory
│  ├─ 🔥 [CORE] weakSector_card_eq_two          ➔ Outbound to: Vorticity.PhaseVorticityTensor, Axioms.Trajectory
│  ├─ 🔥 [CORE] vorticityChiralProfile_weights_of_minimal_frustration  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] vorticityChiralProfile_algebraic_mixed_weight  ➔ Outbound to: Vorticity.PhaseVorticityTensor, Axioms.Trajectory
│  ├─ ⚙️ [DEF]  nodalFluxDim                    ➔ Outbound to: Vorticity.PhaseVorticityTensor, Axioms.Trajectory
│  ├─ ⚙️ [DEF]  posSectorDim                    ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  weakSectorDim                   ➔ Outbound to: Axioms.Trajectory
│  ├─ ⚙️ [DEF]  simplexFrustrationDim          
│  ├─ ⚙️ [DEF]  vorticityUpperChannels         
│  ├─ ⬜ [TRIV] vorticityUpperChannels_card    
│  ├─ ⚙️ [DEF]  activeVorticityChannelsDim      ➔ Outbound to: Vorticity.PhaseVorticityTensor, Axioms.Trajectory
│  ├─ ⚙️ [DEF]  derivedWindingDim               ➔ Outbound to: Vorticity.PhaseVorticityTensor, Axioms.Trajectory
│  ├─ ⚙️ [DEF]  vorticityChiralProfileDim       ➔ Outbound to: Dynamics.IsPmadFlow, Vorticity.PhaseVorticityTensor, Axioms.Trajectory
│  ├─ ⚙️ [DEF]  IsPmadFlowSubbundlePlateauDim   ➔ Outbound to: Dynamics.IsPmadFlow, Axioms.Trajectory
│  ├─ ⚙️ [DEF]  ChiralVorticityRegime           ➔ Outbound to: Metrics.AttractorDimensionality, Vorticity.PhaseVorticityTensor, Axioms.Trajectory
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
│  ├─ 🔥 [CORE] overlap_weighted_anomaly_inflow  ➔ Outbound to: Spectrum.normalizedModeOverlap, Metrics.phaseInnerProduct, Spectrum.normalizedModeOverlap_nonneg
│  ├─ 🔥 [CORE] orthogonal_bulk_modes_zero_inflow  ➔ Outbound to: Vorticity.PhaseVorticityTensor, Spectrum.normalizedModeOverlap, Metrics.phaseInnerProduct, Spectrum.orthogonal_modes_decouple, Spectrum.HasCrossDimensionalOverlap, Dynamics.IsPmadFlow
│  ├─ ⚙️ [DEF]  FourDimChiralVorticityRegime    ➔ Outbound to: Metrics.AttractorDimensionality, Dynamics.IsPmadFlow, Vorticity.PhaseVorticityTensor, Axioms.Trajectory
│  ├─ ⚙️ [DEF]  FourDimChiralVorticityRegime.k_s  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] FourDimChiralVorticityRegime.hk_bounds  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] FourDimChiralVorticityRegime.h_su3  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] FourDimChiralVorticityRegime.h_su2  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] FourDimChiralVorticityRegime.h_yy  ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] FourDimChiralVorticityRegime.h_cube  ➔ Outbound to: Axioms.Trajectory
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
│  ├─ 🔥 [CORE] fourDimChiralVorticityRegime_nonempty  ➔ Outbound to: Dynamics.IsPmadFlow
│  ├─ 🔥 [CORE] physlib_quantum_probability_general_bridge  ➔ Outbound to: Axioms.Trajectory, Probability.ResonantPhaseRegime, Probability.AmplitudeWeight, Probability.born_rule_noise_degradation_of_regime, Probability.MacroscopicBornProbability
│  ├─ 🔥 [CORE] amplitude_weight_equals_quantum_norm  ➔ Outbound to: Probability.AmplitudeWeight
│  ├─ 🔥 [CORE] physlib_off_diagonal_decoherence_bound  ➔ Outbound to: Axioms.Trajectory, Probability.ResonantPhaseRegime, Probability.AmplitudeWeight, Probability.born_rule_noise_degradation_of_regime, Probability.MacroscopicBornProbability, Probability.pmad_flow_noise_diff_bound
│  ├─ ⬜ [TRIV] bundled_pmad_channel_evaluation 
│  ├─ 🔥 [CORE] pmad_flow_tracks_bundled_cptp_output  ➔ Outbound to: Axioms.Trajectory, Probability.ResonantPhaseRegime, Probability.AmplitudeWeight, Dynamics.TimeAveragedStiffnessMatrix, Probability.MacroscopicBornProbability, Dynamics.IsPmadFlow
│  ├─ 🔥 [CORE] timeAveragedStiffness_on_gauge_orbit  ➔ Outbound to: Dynamics.TimeAveragedStiffnessMatrix, Dynamics.IsPmadFlow, Dynamics.kuramoto_gauge_orbit_forward_invariant, Axioms.Trajectory
│  ├─ 🔥 [CORE] pmadDynamicStiffness_det_of_flow  ➔ Outbound to: Dynamics.IsPmadFlow, Axioms.Trajectory
│  ├─ 🔥 [CORE] vorticity_four_dim_independent_channel_count  ➔ Outbound to: Vorticity.vorticity_tensor_antisymmetric, Metrics.AttractorDimensionality, Vorticity.PhaseVorticityTensor, Axioms.Trajectory
│  ├─ 🔥 [CORE] emergent_chiral_vorticity_and_sm_spectrum  ➔ Outbound to: Metrics.AttractorDimensionality, Renormalization.rg_flow_c_theorem_analog, Vorticity.PhaseVorticityTensor, Axioms.Trajectory
│  ├─ ⚙️ [DEF]  toThreeGenSMCharges             ➔ Outbound to: Axioms.Trajectory
│  ├─ 🔥 [CORE] sm_accs_of_eq_three             ➔ Outbound to: Vorticity.PhaseVorticityTensor
│  ├─ 🔥 [CORE] pmad_flow_spectrum_satisfies_sm_accs  ➔ Outbound to: Spectrum.SpectralScanConfig.freqAt, Vorticity.PhaseVorticityTensor, Axioms.Trajectory, Metrics.AttractorDimensionality, Spectrum.IsResonanceHit, Spectrum.resonanceScan, Spectrum.SpectralScanConfig, Spectrum.SpectralScanConfig., Dynamics.IsPmadFlow
│  ├─ ⚙️ [DEF]  IsVorticityModeHiggsPlateau     ➔ Outbound to: Dynamics.IsPmadFlow, Axioms.Trajectory
│  ├─ ⚙️ [DEF]  pmadEmergentHiggsPotential      ➔ Outbound to: Vorticity.MacroscopicPhaseCurrent, Metrics.AttractorDimensionality, Vorticity.PhaseVorticityTensor
│  ├─ 🔥 [CORE] pmad_vorticity_singlet_mode_derives_higgs_potential  ➔ Outbound to: Vorticity.PhaseVorticityTensor, Axioms.Trajectory, Metrics.AttractorDimensionality, Renormalization.rg_flow_c_theorem_analog, Vorticity.MacroscopicPhaseCurrent, Dynamics.IsPmadFlow
│  ├─ 🔥 [CORE] vorticityModeHiggsPlateau_nonempty  ➔ Outbound to: Metrics.CLVComplianceFloor, Axioms.Trajectory, Metrics.SubspaceHyperAngle, Metrics.phaseInnerProduct, Metrics.phaseNorm
│  ├─ 🔥 [CORE] clv_inner_product_and_norm_gauge_reflection_invariant  ➔ Outbound to: Metrics.phaseInnerProduct, Metrics.phaseNorm
│  ├─ 🔥 [CORE] pmad_emergent_z6_stabilizer_of_four_dim_spectrum  ➔ Outbound to: Vorticity.PhaseVorticityTensor, Axioms.Trajectory
│  ├─ ⚙️ [DEF]  lorentzIdxToFin                 ➔ Outbound to: Vorticity.EmergentCoordinateMetricData
│  ├─ ⚙️ [DEF]  toPhyslibCoordinateMetric       ➔ Outbound to: Vorticity.EmergentCoordinateMetricData, Metrics.CLVComplianceFloor
│  ├─ 🔥 [CORE] pmad_flow_emergent_metric_physlib_bridge  ➔ Outbound to: Metrics.CLVComplianceFloor, Axioms.Trajectory, Metrics.SubspaceHyperAngle, Dynamics.IsAdmissibleAttractor, Dynamics.CovariantTangentSplitting, Vorticity.MicroscaleStiffnessOp, Vorticity.buildEmergentCoordinateMetricData, Vorticity.emergentCoordinateMetric_entrywise_bound
│  ├─ 🔥 [CORE] pmad_flow_emergent_metric_vacuum_einstein_and_kretschmann_flat  ➔ Outbound to: Axioms.Trajectory, Metrics.SubspaceHyperAngle, Dynamics.CovariantTangentSplitting, Vorticity.MicroscaleStiffnessOp, Vorticity.buildEmergentCoordinateMetricData
│  ├─ ⚙️ [DEF]  pmadSphericalDiag              
│  ├─ ⚙️ [DEF]  pmadSphericalCoordinateMetric   ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Metrics.CLVComplianceFloor, Vorticity.MicroscaleStiffnessOp
│  ├─ 🔥 [CORE] pmad_emergent_spherical_profile_recovers_upstream_schwarzschild  ➔ Outbound to: Metrics.CLVComplianceFloor, Axioms.Trajectory, Vorticity.vorticity_harmonic_and_gauss_flux_uniqueness, Dynamics.CovariantTangentSplitting, Vorticity.MicroscaleStiffnessOp, Vorticity.HarmonicElectroVorticityField
│  ├─ ⚙️ [DEF]  pmadUpstreamRNChart            
│  ├─ ⬜ [TRIV] pmadUpstreamRNChart_ricciComp_eq_zero 
│  ├─ 🔥 [CORE] pmadUpstreamRNChart_einsteinComp_eq_zero  ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity
│  ├─ 🔥 [CORE] pmad_emergent_rn_profile_recovers_upstream_rn  ➔ Outbound to: Metrics.CLVComplianceFloor, Axioms.Trajectory, Vorticity.vorticity_harmonic_and_gauss_flux_uniqueness, Dynamics.PhaseSpaceOccupationDensity, Dynamics.CovariantTangentSplitting, Vorticity.MicroscaleStiffnessOp, Vorticity.HarmonicElectroVorticityField
│  ├─ 🔥 [CORE] pmad_emergent_rnds_profile_recovers_upstream_rnds_and_kretschmann  ➔ Outbound to: Metrics.CLVComplianceFloor, Axioms.Trajectory, Vorticity.vorticity_harmonic_and_gauss_flux_uniqueness, Dynamics.PhaseSpaceOccupationDensity, Dynamics.CovariantTangentSplitting, Vorticity.MicroscaleStiffnessOp, Vorticity.HarmonicElectroVorticityField
│  ├─ ⚙️ [DEF]  pmadIsotropicConformalMetric   
│  ├─ 🔥 [CORE] pmad_isotropic_conformal_preserves_null_cone_and_4d_scalar_curvature  ➔ Outbound to: Dynamics.CovariantTangentSplitting, Metrics.CLVComplianceFloor, Axioms.Trajectory, Vorticity.MicroscaleStiffnessOp
│  ├─ 🔥 [CORE] pmad_weak_field_stiffness_recovers_newtonian_and_tt_plane_wave  ➔ Outbound to: Dynamics.CovariantTangentSplitting, Metrics.CLVComplianceFloor, Axioms.Trajectory, Vorticity.MicroscaleStiffnessOp
│  ├─ ⚙️ [DEF]  chainCoupling                   ➔ Outbound to: Dynamics.KuramotoJacobian
│  ├─ 🔥 [CORE] kuramoto_jacobian_chain_eq_discrete_laplacian  ➔ Outbound to: Dynamics.KuramotoJacobian, Axioms.Trajectory, Dynamics.kuramoto_jacobian_on_gauge_orbit
│  ├─ ⬜ [TRIV] traveling_phase_wave_deriv     
│  ├─ 🔥 [CORE] symmetric_second_diff_tendsto_deriv2  ➔ Outbound to: Dynamics.KuramotoJacobian
│  ├─ 🔥 [CORE] kuramoto_chain_continuum_second_deriv_limit  ➔ Outbound to: Dynamics.KuramotoJacobian, Axioms.Trajectory
│  ├─ ⚙️ [DEF]  cubicLatticeCoupling3D          ➔ Outbound to: Dynamics.KuramotoJacobian
│  ├─ 🔥 [CORE] kuramoto_jacobian_3d_cubic_lattice_eq_discrete_laplacian  ➔ Outbound to: Dynamics.KuramotoJacobian, Axioms.Trajectory, Dynamics.kuramoto_jacobian_on_gauge_orbit
│  ├─ ⬜ [TRIV] traveling_phase_wave_solves_minkowskiDalembertian 
│  ├─ 🔥 [CORE] planeWave_hComp_apply           ➔ Outbound to: Dynamics.KuramotoJacobian
│  ├─ 🔥 [CORE] pmad_kuramoto_lattice_derives_tt_gravitational_waves  ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Dynamics.KuramotoJacobian, Axioms.Trajectory
│  ├─ ⚙️ [DEF]  graphLaplacianDensity           ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory
│  ├─ 🔥 [CORE] graphLaplacianDensity_sum_zero  ➔ Outbound to: Dynamics.PhaseSpaceOccupationDensity, Axioms.Trajectory
│  ├─ 🔥 [CORE] pmad_occupation_density_derives_newtonian_poisson  ➔ Outbound to: Renormalization.ContinuousAttractorDimensionality, Axioms.Trajectory
│  ├─ ⚙️ [DEF]  sakharovInducedInverseNewton    ➔ Outbound to: Renormalization.ContinuousAttractorDimensionality
│  ├─ ⚙️ [DEF]  sakharovInducedEinsteinHilbertDensity  ➔ Outbound to: Renormalization.ContinuousAttractorDimensionality
│  ├─ 🔥 [CORE] pmad_sakharov_induced_gravity_from_spectral_action  ➔ Outbound to: Renormalization.ContinuousAttractorDimensionality, Renormalization.continuous_rg_flow_finite_monotonicity
│  ├─ 🔥 [CORE] pmad_traveling_conformal_wave_ricci_scalar_zero  ➔ Outbound to: Dynamics.CovariantTangentSplitting, Metrics.CLVComplianceFloor, Axioms.Trajectory, Vorticity.MicroscaleStiffnessOp
│  ├─ 🔥 [CORE] pmad_unified_emergent_gravity_from_phase_dynamics  ➔ Outbound to: Renormalization.ContinuousAttractorDimensionality, Metrics.CLVComplianceFloor, Axioms.Trajectory, Dynamics.CovariantTangentSplitting, Dynamics.KuramotoJacobian, Dynamics.sheared_kuramoto_tangent_splitting, Vorticity.MicroscaleStiffnessOp
│  ├─ 🔥 [CORE] pmad_unified_emergent_gravity_witness  ➔ Outbound to: Renormalization.ContinuousAttractorDimensionality, Dynamics.shearedCoupling, Metrics.CLVComplianceFloor, Dynamics.shearedTrajectory, Metrics.sheared_clv_compliance_floor_pos, Vorticity.PhaseVelocityGradient, Dynamics.sheared_kuramoto_tangent_splitting, Vorticity.MicroscaleStiffnessOp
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


