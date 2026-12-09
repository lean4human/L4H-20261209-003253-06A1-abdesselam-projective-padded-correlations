import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal

/-- The complex unit sphere that lifts the spins in `CP^(N - 1)`. -/
abbrev AbdesselamProjective.Spin (N : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1

/-- All unordered pairs of distinct sites, represented by their increasing order. -/
abbrev AbdesselamProjective.Pair (p : ℕ) : Type :=
  {e : Fin p × Fin p // e.1 < e.2}

/-- The unit sphere's surface measure from real Euclidean volume, normalized to mass one
in positive complex dimension. -/
noncomputable def AbdesselamProjective.spinMeasure (N : ℕ) :
    Measure (AbdesselamProjective.Spin N) :=
  letI := InnerProductSpace.complexToReal (G := EuclideanSpace ℂ (Fin N))
  let surface := (volume : Measure (EuclideanSpace ℂ (Fin N))).toSphere
  (surface Set.univ)⁻¹ • surface

/-- The free moment of the monomial with exponent vector `w`. -/
noncomputable def AbdesselamProjective.moment (N p : ℕ)
    (w : AbdesselamProjective.Pair p → ℕ) : ℝ :=
  ∫ z : Fin p → AbdesselamProjective.Spin N,
    ∏ e : AbdesselamProjective.Pair p,
      (‖⟪(z e.val.1).val, (z e.val.2).val⟫_ℂ‖ ^ 2) ^ w e
      ∂(Measure.pi fun _ : Fin p => AbdesselamProjective.spinMeasure N)

/-- Abdesselam, arXiv:2207.07603v2, §4 Problem 1, complex projective model. -/
def wishpool_target_prop : Prop :=
  ∀ (N p : ℕ), 0 < N →
    ∀ (u a b : AbdesselamProjective.Pair p → ℕ), u ≠ 0 →
      AbdesselamProjective.moment N p (u + a) *
          AbdesselamProjective.moment N p (u + b) ≤
        AbdesselamProjective.moment N p (u + a + b) *
          AbdesselamProjective.moment N p u
