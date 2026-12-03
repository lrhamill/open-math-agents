import OMAReductions.R_mo_350448_R1_H1_R1

-- Step mo-350448.R1.H1.R1.H1: hypothesis H1 of reduction mo-350448.R1.H1.R1
-- Credit: @lrhamill

open OMA.S_mo_350448

theorem OMA.solution : OMA.R_mo_350448_R1_H1_R1.H1 := by
  rintro ⟨k, hk, bound⟩
  have hkReal : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkSqrt : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 hkReal
  refine ⟨(Real.sqrt (k : ℝ))⁻¹, inv_pos.mpr hkSqrt, ?_⟩
  intro G _ _ comm
  have hcard : (Fintype.card G : ℝ) ≤ (k : ℝ) * (Sid G : ℝ) ^ 2 := by
    exact_mod_cast bound G comm
  have hsqrt := Real.sqrt_le_sqrt hcard
  rw [Real.sqrt_mul hkReal.le, Real.sqrt_sq (Nat.cast_nonneg (Sid G))] at hsqrt
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ hkSqrt).mpr (by simpa only [mul_comm] using hsqrt)

