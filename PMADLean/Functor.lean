module

public import PMADLean.Axioms
public import PMADLean.Dynamics
public import PMADLean.Metrics
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

namespace PMADLean.Functor

open BigOperators
open PMADLean.Axioms
open PMADLean.Dynamics
open PMADLean.Metrics

/-- A unit-norm phase spinor on an `N`-channel PMAD register (`phaseInnerProduct vec vec = 1`),
    with metric geometry induced directly by `PMADLean.Metrics.phaseInnerProduct`. -/
structure UnitSpinor (N : ℕ) where
  vec : Fin N → ℝ
  norm_sq_eq_one : phaseInnerProduct vec vec = 1

/-- Squared emergent phase-metric distance `‖u - v‖_φ² = ∑ i, (u i - v i)²` induced by
    `PMADLean.Metrics.phaseInnerProduct`. -/
def spinorDistSq {N : ℕ} (u v : Fin N → ℝ) : ℝ :=
  phaseInnerProduct (fun i => u i - v i) (fun i => u i - v i)

/-- Phase-quotient category: objects are semantic quotient classes `Obj`,
    and every morphism `f : Hom X Y` is realized by a spinor rotor in `UnitSpinor N`. -/
structure PhaseCat (N : ℕ) where
  Obj : Type*
  Hom : Obj → Obj → Type*
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  realize : ∀ {X Y}, Hom X Y → UnitSpinor N
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- An `ε`-equivariant functor between two `PhaseCat` categories `C` and `D`
    with bounded emergent spinor composition defect `ε ≥ 0`. -/
structure PhaseFunctor {N : ℕ} (C D : PhaseCat N) (ε : ℝ) where
  mapObj : C.Obj → D.Obj
  mapHom : ∀ {X Y}, C.Hom X Y → D.Hom (mapObj X) (mapObj Y)
  map_id : ∀ X, mapHom (C.id X) = D.id (mapObj X)
  map_comp_defect : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z),
    spinorDistSq
      (D.realize (mapHom (C.comp f g))).vec
      (D.realize (D.comp (mapHom f) (mapHom g))).vec ≤ ε

/-- Theorem 1: Exact Commutative-Diagram Closure on Spinors (`ε = 0`). -/
theorem exact_functor_commutes_on_spinors {N : ℕ} {C D : PhaseCat N}
    (F : PhaseFunctor C D 0) {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) :
    (D.realize (F.mapHom (C.comp f g))).vec =
      (D.realize (D.comp (F.mapHom f) (F.mapHom g))).vec := by
  have h := F.map_comp_defect f g
  unfold spinorDistSq phaseInnerProduct at h
  ext i
  have hi_le : ((D.realize (F.mapHom (C.comp f g))).vec i -
                (D.realize (D.comp (F.mapHom f) (F.mapHom g))).vec i) ^ 2 ≤ 0 := by
    have h_single := Finset.single_le_sum
      (f := fun j : Fin N =>
        ((D.realize (F.mapHom (C.comp f g))).vec j -
         (D.realize (D.comp (F.mapHom f) (F.mapHom g))).vec j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h_sq : ∑ j : Fin N,
        ((D.realize (F.mapHom (C.comp f g))).vec j -
         (D.realize (D.comp (F.mapHom f) (F.mapHom g))).vec j) *
        ((D.realize (F.mapHom (C.comp f g))).vec j -
         (D.realize (D.comp (F.mapHom f) (F.mapHom g))).vec j) ≤ 0 := h
    simp_rw [← sq] at h_sq
    linarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi_le (sq_nonneg _)))

/-- Colimit / Pushout distortion energy of a candidate synthesis spinor `q` against
    a finite family of active cartridge attractors `a_c` weighted by Bayesian routing
    probabilities `w_c` (`∑ w_c = 1`). -/
def colimitPushoutEnergy {N : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (a : ι → (Fin N → ℝ)) (q : Fin N → ℝ) : ℝ :=
  ∑ c : ι, w c * spinorDistSq q (a c)

/-- Weighted spinor barycenter `μ_i = ∑ c, w_c * a_{c, i}` across active cartridges. -/
def weightedSpinorBarycenter {N : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (a : ι → (Fin N → ℝ)) : Fin N → ℝ :=
  fun i => ∑ c : ι, w c * a c i

/-- Theorem 2: Exact Emergent-Metric Colimit Decomposition Identity. -/
theorem colimit_energy_barycenter_identity {N : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw_sum : ∑ c : ι, w c = 1)
    (a : ι → (Fin N → ℝ)) (q : Fin N → ℝ) :
    let μ := weightedSpinorBarycenter w a
    colimitPushoutEnergy w a q =
      colimitPushoutEnergy w a μ + spinorDistSq q μ := by
  intro μ
  unfold colimitPushoutEnergy spinorDistSq phaseInnerProduct
  have h_expand : ∀ c : ι,
      w c * ∑ i : Fin N, (q i - a c i) * (q i - a c i) =
        (w c * ∑ i : Fin N, (μ i - a c i) * (μ i - a c i)) +
        (w c * ∑ i : Fin N, (q i - μ i) * (q i - μ i)) +
        (∑ i : Fin N, 2 * (q i - μ i) * (w c * (μ i - a c i))) := by
    intro c
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [h_expand, Finset.sum_add_distrib]
  have h_norm_term :
      (∑ c : ι, w c * ∑ i : Fin N, (q i - μ i) * (q i - μ i)) =
        ∑ i : Fin N, (q i - μ i) * (q i - μ i) := by
    rw [← Finset.sum_mul, hw_sum, one_mul]
  have h_cross_zero :
      (∑ c : ι, ∑ i : Fin N, 2 * (q i - μ i) * (w c * (μ i - a c i))) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    simp_rw [← Finset.mul_sum]
    have h_bary_i : ∑ c : ι, w c * (μ i - a c i) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
      dsimp [μ, weightedSpinorBarycenter]
      exact sub_self _
    rw [h_bary_i, mul_zero]
  rw [h_norm_term, h_cross_zero, add_zero]

/-- Theorem 3: Functorial Pushout Barycenter Minimizes Multi-Cartridge Colimit Energy. -/
theorem barycenter_minimizes_colimit_energy {N : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw_sum : ∑ c : ι, w c = 1)
    (a : ι → (Fin N → ℝ)) (q : Fin N → ℝ) :
    colimitPushoutEnergy w a (weightedSpinorBarycenter w a) ≤
      colimitPushoutEnergy w a q := by
  rw [colimit_energy_barycenter_identity w hw_sum a q]
  have h_nonneg : 0 ≤ spinorDistSq q (weightedSpinorBarycenter w a) := by
    unfold spinorDistSq phaseInnerProduct
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  linarith

/-- CLV-Regularized Functorial Pushout Energy (`Metrics.SubspaceHyperAngle` + `CLVComplianceFloor`):
    Couples the multi-cartridge colimit energy to the Covariant Lyapunov Vector (CLV)
    subspace hyper-angle `θ_CLV(t) = SubspaceHyperAngle split t` between competing attractor
    bundles (`E_s(t)`, `E_u(t)`), adding `CLVComplianceFloor α split t * spinorDistSq q μ`
    to prevent degenerate collapse when two cartridges approach collinear shear (`θ_CLV → 0`). -/
noncomputable def clvRegularizedPushoutEnergy
    {M : Type*} [DecidableEq M] [Fintype M]
    {κ : M → M → ℝ} {ϕ : Trajectory M} {lambda_s : ℝ}
    (split : CovariantTangentSplitting κ ϕ lambda_s) (α t : ℝ)
    {N : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (a : ι → (Fin N → ℝ)) (q : Fin N → ℝ) : ℝ :=
  let μ := weightedSpinorBarycenter w a
  colimitPushoutEnergy w a q + CLVComplianceFloor α split t * spinorDistSq q μ

/-- Theorem 4 (CLV Hyper-Angle Singularity Censorship for Functorial Colimits):
    When `α > 0` and competing cartridge subbundles maintain non-collinear CLV hyper-angle
    `SubspaceHyperAngle split t ∈ (0, π / 2)` (`Metrics.clv_compliance_floor_pos`),
    `clvRegularizedPushoutEnergy` has strictly positive compliance stiffness `CLVComplianceFloor α split t > 0`
    and uniquely minimizes at `μ = weightedSpinorBarycenter w a` with strict quadratic gap! -/
theorem clv_regularized_pushout_strictly_coercive
    {M : Type*} [DecidableEq M] [Fintype M]
    {κ : M → M → ℝ} {ϕ : Trajectory M} {lambda_s : ℝ}
    (split : CovariantTangentSplitting κ ϕ lambda_s) (α t : ℝ)
    (hα : 0 < α)
    (h_pos : 0 < SubspaceHyperAngle split t)
    (h_lt : SubspaceHyperAngle split t < Real.pi / 2)
    {N : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw_sum : ∑ c : ι, w c = 1)
    (a : ι → (Fin N → ℝ)) (q : Fin N → ℝ) :
    let μ := weightedSpinorBarycenter w a
    0 < CLVComplianceFloor α split t ∧
    clvRegularizedPushoutEnergy split α t w a q =
      colimitPushoutEnergy w a μ +
        (1 + CLVComplianceFloor α split t) * spinorDistSq q μ ∧
    colimitPushoutEnergy w a μ ≤ clvRegularizedPushoutEnergy split α t w a q := by
  intro μ
  have hε : 0 < CLVComplianceFloor α split t :=
    clv_compliance_floor_pos α hα split t h_pos h_lt
  have h_id : clvRegularizedPushoutEnergy split α t w a q =
      colimitPushoutEnergy w a μ +
        (1 + CLVComplianceFloor α split t) * spinorDistSq q μ := by
    unfold clvRegularizedPushoutEnergy
    dsimp only [μ]
    rw [colimit_energy_barycenter_identity w hw_sum a q]
    ring
  have h_dist_nonneg : 0 ≤ spinorDistSq q μ := by
    unfold spinorDistSq phaseInnerProduct
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  refine ⟨hε, h_id, ?_⟩
  rw [h_id]
  nlinarith

end PMADLean.Functor
