import Mathlib.Tactic

open Matrix

theorem test_linear_independent (A : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ) (hu_ne : u ≠ 0) (hv_ne : v ≠ 0) 
  (hu : A *ᵥ u = 1 • u) (hv : A *ᵥ v = 2 • v) : LinearIndependent ℂ ![u, v] := by

  rw[linearIndependent_fin2]
  constructor
  · exact Ne.symm (Ne.intro (id (Ne.symm hv_ne)))
  · by_contra! h
    obtain ⟨a, ha⟩ := h
    simp at ha
    have h : u = 0 := by
      have : u = 2 • u := by
        calc
          u = 1 • u := by rw [one_smul]
          _ = A *ᵥ u := by rw [hu]
          _ = A *ᵥ (a • v) := by rw [ha]
          _ = a • (A *ᵥ v) := by rw [mulVec_smul]
          _ = a • (2 • v) := by rw [hv]
          _ = 2 • (a • v) := by rw [smul_comm]
          _ = 2 • u := by rw [ha]
      rw [two_smul] at this
      exact left_eq_add.mp this
    contradiction
