#!/usr/bin/env python3
"""
Downgrade internal stepping-stone and [TRIV] helper declarations from `theorem` to `lemma`
across PMADLean/*.lean while preserving all flagship theorems and bridges.

Usage:
    python3 scripts/downgrade_lemmas.py --dry-run
    python3 scripts/downgrade_lemmas.py
"""

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent / "PMADLean"

DOWNGRADE_TARGETS = {
    # Dynamics.lean ([TRIV] & internal stepping stones)
    "shearedTrajectory_is_pmad_flow",
    "sheared_jacobian_apply",
    "sheared_jacobian_stable_eigen",
    "sheared_jacobian_unstable_eigen",
    "kuramoto_gronwall_contraction",
    "sheared_variational_zero_unique",
    "jordan_ineq_nonneg",
    "jordan_signed_mul_sin",
    "stability_under_bounded_perturbations",
    "eventually_sign_preserved_of_tendsto",
    "cell_mutation_scale_bounds",
    # Metrics.lean ([TRIV] helpers)
    "spatial_locality_collapse",
    "metric_singularity_censorship",
    "compliance_metric_diagonal_bound",
    "compliance_floor_monotonicity",
    "compliance_floor_divergence_bounds",
    "compliance_metric_positivity",
    "attractor_dimensionality_bounds",
    "attractor_dimensionality_le_trans_degree",
    "thermodynamic_density_regularity_bound",
    # Renormalization.lean ([TRIV] helpers)
    "rg_flow_monotonicity",
    "rg_flow_component_bounds",
    "continuous_rg_flow_monotonicity",
    "continuous_rg_flow_finite_monotonicity",
    # Vorticity.lean ([TRIV] & internal helpers)
    "vorticity_tensor_antisymmetric",
    "compliance_floor_prevents_spacetime_singularity",
    "macroscopic_geodesic_completeness_invariant",
    # Spectrum.lean ([TRIV] helpers)
    "resonanceScan_mem_spec",
    "normalizedModeOverlap_comm",
    "normalizedModeOverlap_nonneg",
    # Test.lean ([TRIV] & intermediate runtime lemmas)
    "executionStepCount_polynomial",
    "spiral_shor_like_subexponential_bound",
    "mean_field_velocity_bounded",
    "global_non_linear_lattice_convergence",
    # PhyslibBridge.lean ([TRIV], demo witnesses, & internal stepping stones)
    "kuramotoWeightedTorque_bound_of_plateau",
    "kuramotoWeightedTorque_taylor5_bound",
    "pmad_flow_subbundle_plateau_derives_linear_balance",
    "pmad_flow_subbundle_plateau_derives_cubic_balance",
    "posSector_card_eq_three_of_minimal_frustration",
    "phaseVorticityTensor_diag_zero",
    "phaseVorticityTensor_determined_by_upper4",
    "activeVorticityChannels_card_bounds",
    "weakSector_card_eq_two",
    "FourDimChiralVorticityRegimeCoordFree.hk_bounds",
    "vorticity_four_dim_independent_channel_count",
    "vorticityUpperChannels_card",
    "minimal_simplex_partition_dim3_is_two_two",
    "minimal_simplex_partition_dim12_is_seven_six",
    "demoSpec12_ir_dim",
    "chiral_anomaly_requires_square_discriminant",
    "projected_subbundle_anomaly_inflow",
    "orthogonal_hidden_sector_preserves_visible_anomaly_cancellation",
    "demoSpec_ir_dim",
    "demoCoupling5_nodalFlux",
    "demoCoupling5_posSector",
    "demoCoupling5_weakSector",
    "demoCoupling5_col_supp",
    "demoCoupling5_weak_supp",
    "demoCoupling4_vorticity",
    "demo_active_channels_eq",
    "demo_derived_winding",
    "stationary_twist_is_subbundle_plateau2",
    "stationary_twist_is_subbundle_plateau4",
    "fourDimChiralVorticityRegimeCoordFree_nonempty",
    "bundled_pmad_channel_evaluation",
    "sm_accs_of_eq_three",
    "vorticityModeHiggsPlateau_nonempty",
    "pmadUpstreamRNChart_ricciComp_eq_zero",
    "pmadUpstreamRNChart_einsteinComp_eq_zero",
    "traveling_phase_wave_deriv",
    "symmetric_second_diff_tendsto_deriv2",
    "traveling_phase_wave_solves_minkowskiDalembertian",
    "planeWave_hComp_apply",
    "graphLaplacianDensity_sum_zero",
    "pmad_unified_emergent_gravity_witness",
}

DECL_RE = re.compile(
    r"^(\s*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*)theorem(\s+)([A-Za-z0-9_'.]+)\b"
)


def main() -> None:
    dry_run = "--dry-run" in sys.argv
    total_changed = 0
    matched_names: set[str] = set()

    for lean_file in sorted(ROOT.glob("*.lean")):
        lines = lean_file.read_text(encoding="utf-8").splitlines(keepends=True)
        new_lines: list[str] = []
        file_changes = 0

        for idx, line in enumerate(lines, start=1):
            m = DECL_RE.match(line)
            if m and m.group(3) in DOWNGRADE_TARGETS:
                name = m.group(3)
                matched_names.add(name)
                replaced = f"{m.group(1)}lemma{m.group(2)}{name}" + line[m.end() :]
                new_lines.append(replaced)
                file_changes += 1
                total_changed += 1
                print(f"{lean_file.name}:{idx}: theorem {name} -> lemma {name}")
            else:
                new_lines.append(line)

        if file_changes and not dry_run:
            lean_file.write_text("".join(new_lines), encoding="utf-8")

    missing = sorted(DOWNGRADE_TARGETS - matched_names)
    mode = "DRY RUN" if dry_run else "APPLIED"
    print(f"\n[{mode}] Downgraded {total_changed} declarations across {ROOT}.")
    if missing:
        print(f"Already `lemma` or not found ({len(missing)}): {', '.join(missing)}")


if __name__ == "__main__":
    main()
