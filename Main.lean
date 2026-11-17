import Mathlib.Tactic

open Matrix

theorem test_linear_independent (A : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) (hu_ne : u ≠ 0) (hv_ne : v ≠ 0) 
  (hu : A *ᵥ u = 1 • u) (hv : A *ᵥ v = 2 • v) : LinearIndependent ℝ ![u, v] := by

  rw[linearIndependent_fin2]
  constructor
  · exact Ne.symm (Ne.intro (id (Ne.symm hv_ne)))
  · by_contra! h
    sorry