import Mathlib.Tactic
import Mathlib.LinearAlgebra.LinearIndependent.Basic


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


theorem eigenvectors_linear_independent {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] 
  (A : Matrix ι ι ℂ)  (v : Fin n → (ι → ℂ)) (u : Fin n → ℂ) 
  (hu : Function.Injective u) (hv_ne : ∀ i, v i ≠ 0) (hv_eig : ∀ i, Matrix.mulVec A (v i) = u i • v i) :
    LinearIndependent ℂ v := by

  induction n with
  | zero =>
    exact linearIndependent_empty_type

  | succ k ih =>
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let f : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := Matrix.mulVecLin A

    have h_apply_f : ∑ i : Fin (k + 1), (c i * u i) • v i = 0 := by
      calc
        ∑ i, (c i * u i) • v i
          = ∑ i, c i • (u i • v i) := by simp only [mul_smul]
        _ = ∑ i, c i • f (v i) := by simp only [f, Matrix.mulVecLin_apply, hv_eig]
        _ = f (∑ i, c i • v i) := by rw [map_sum]; simp only [map_smul]
        _ = f 0 := by rw [hc]
        _ = 0 := by exact LinearMap.map_zero f

    have u0 : ∑ i : Fin (k + 1), (c i * u 0) • v i = 0 := by
      calc
         ∑ i, (c i * u 0) • v i = ∑ i, u 0 • (c i • v i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [mul_comm, mul_smul]
        _ = u 0 • ∑ i, c i • v i := by exact Eq.symm Finset.smul_sum
        _ = u 0 • (0 : ι → ℂ) := by rw [hc]
        _ = 0 := by exact MulActionWithZero.smul_zero (u 0)
    
    have remove_u0 : ∑ i : Fin (k + 1), (c i * (u i - u 0)) • v i = 0 := by
      calc
        ∑ i, (c i * (u i - u 0)) • v i = (∑ i, (c i * u i) • v i) - (∑ i, (c i * u 0) • v i) := by sorry
        _ = 0 := by sorry

    sorry
