module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace PMADLean.Axioms

open Filter

variable (N : Type*) [Finite N]

-- =========================================================================
-- 🌌 AXIOM A1 — Phase Primacy
-- =========================================================================
def PhaseState := N → ℝ
def Trajectory := ℝ → PhaseState N

-- Synthesize the Pi topology natively for PhaseState so Lean never throws an instance error
instance [TopologicalSpace ℝ] : TopologicalSpace (PhaseState N) := 
  Pi.topologicalSpace


-- =========================================================================
-- 🌀 AXIOM A2 & 🛡️ AXIOM A3 — Attractor Determinism & Stability over Symmetry
-- =========================================================================

def IsDynamicallyStable (lambda : ℝ) : Prop :=
  lambda ≤ 0

/-- Axiom A2: An attractor set A is structurally stable under a global 
    time-averaged maximum Lyapunov parameter `lambda` (defaulting implicitly to -1) 
    iff it can be resolved as the strict intersection of a nested open stack, 
    where the stability condition (IsDynamicallyStable lambda) forces the dynamic 
    trajectory to restrict to tighter open sheets over time. -/
def AttractorSet (N : Type*) (IsFlow : Trajectory N → Prop)
    (A : Set (PhaseState N)) (lambda_bound : ℝ) : Prop :=
  IsDynamicallyStable lambda_bound →
  ∀ (ϕ : Trajectory N), IsFlow ϕ →
    ∃ (𝓤 : ℝ → Set (PhaseState N)),
      (∀ α, IsOpen (𝓤 α)) ∧
      (⋂ α > 0, 𝓤 α = A) ∧
      (∀ α₁ α₂, α₁ ≤ α₂ → 𝓤 α₁ ⊆ 𝓤 α₂) ∧
      (∀ t > 0, ϕ t ∈ 𝓤 (Real.exp (lambda_bound * t)))

-- =========================================================================
-- ⚡ AXIOM A4 — Ubiquitous Resonance
-- =========================================================================
def UbiquitousResonance (R : N → N → ℝ) : Prop :=
  ∀ i j, 0 < R i j ∧ R i j ≤ 1
  
end PMADLean.Axioms
