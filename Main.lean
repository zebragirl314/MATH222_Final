import Mathlib.Tactic
import Mathlib.LinearAlgebra.LinearIndependent.Basic


open Matrix

/-- test -/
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
          = ∑ i, c i • (u i • v i) := by simp_rw[mul_smul]
        _ = ∑ i, c i • f (v i) := by simp_rw[f, Matrix.mulVecLin_apply, hv_eig]
        _ = f (∑ i, c i • v i) := by rw[map_sum]; simp_rw[map_smul]
        _ = f 0 := by rw[hc]
        _ = 0 := by exact LinearMap.map_zero f

    have u_kp1 : ∑ i : Fin (k + 1), (c i * u (Fin.last k)) • v i = 0 := by
      calc
         ∑ i, (c i * u (Fin.last k)) • v i = ∑ i, u (Fin.last k) • (c i • v i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw[mul_comm, mul_smul]
        _ = u (Fin.last k) • ∑ i, c i • v i := by exact Eq.symm Finset.smul_sum
        _ = u (Fin.last k) • (0 : ι → ℂ) := by rw [hc]
        _ = 0 := by exact MulActionWithZero.smul_zero (u (Fin.last k))
    
    have remove_u_kp1 : ∑ i : Fin (k + 1), (c i * (u i - u (Fin.last k))) • v i = 0 := by
      calc
        ∑ i, (c i * (u i - u (Fin.last k))) • v i = 
        (∑ i, (c i * u i) • v i) - (∑ i, (c i * u (Fin.last k)) • v i) := by simp_rw[mul_sub, sub_smul, Finset.sum_sub_distrib]
        _ = (∑ i, (c i * u i) • v i) := by rw[u_kp1]; norm_num
        _ = 0 := by rw[h_apply_f]
        
    rw [Fin.sum_univ_castSucc] at remove_u_kp1
    simp_rw[sub_self, mul_zero, zero_smul, add_zero] at remove_u_kp1

    have hc_inductive : ∀ i : Fin k, c i.castSucc = 0 := by
      have ih_inst := ih (fun i : Fin k => v i.castSucc) (fun i : Fin k => u i.castSucc)
        (fun i j hij => Fin.castSucc_inj.mp (hu hij))
        (fun i => hv_ne i.castSucc)
        (fun i => hv_eig i.castSucc)
      rw [Fintype.linearIndependent_iff] at ih_inst
      have h_prod := ih_inst (fun i : Fin k => c i.castSucc * (u i.castSucc - u (Fin.last k))) remove_u_kp1
      intro i
      have h_ne : u i.castSucc - u (Fin.last k) ≠ 0 := by
        rw [sub_ne_zero]
        intro heq
        exact Fin.castSucc_ne_last i (hu heq)
      exact (mul_eq_zero_iff_right h_ne).mp (h_prod i)

      
    have hc_last : c (Fin.last k) = 0 := by
      rw[Fin.sum_univ_castSucc] at hc
      simp_rw[hc_inductive, zero_smul, Finset.sum_const_zero, zero_add] at hc
      exact(smul_eq_zero.mp hc).resolve_right (hv_ne (Fin.last k))

    exact Fin.lastCases hc_last hc_inductive
