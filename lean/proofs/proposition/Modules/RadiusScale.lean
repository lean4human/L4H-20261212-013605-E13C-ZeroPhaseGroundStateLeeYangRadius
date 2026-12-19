import PhysicalGround
import AffineZero

open scoped BigOperators

theorem EPRCertificate.sqrt_two_radius : (Real.sqrt (1 / 2))⁻¹ = Real.sqrt 2 := by
  have h : Real.sqrt 2 * Real.sqrt (1 / 2) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    norm_num
  field_simp
  linarith only [h]

theorem EPRCertificate.scaled_radius (z : ℂ) (hz : ‖z‖ < (499 / 500 : ℝ)) :
    ‖(Real.sqrt 2 : ℂ) * z‖ < (Real.sqrt (1 / 2))⁻¹ := by
  rw [EPRCertificate.sqrt_two_radius, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have hz' : ‖z‖ < 1 := lt_trans hz (by norm_num)
  simpa only [mul_one] using mul_lt_mul_of_pos_left hz' (by positivity : 0 < Real.sqrt 2)

theorem EPRCertificate.generating_scale (ψ : (Fin 6 → Fin 2) → ℂ) (z : Fin 6 → ℂ) :
    EPRCertificate.generating ψ (fun i => (Real.sqrt 2 : ℂ) * z i) =
    ∑ b : Fin 6 → Fin 2, ψ b *
      ((Real.sqrt 2 : ℂ) ^ (Finset.univ.filter fun i : Fin 6 => b i = 1).card) *
      ((Finset.univ.filter fun i : Fin 6 => b i = 1).prod z) := by
  unfold EPRCertificate.generating
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]

theorem EPRCertificate.zero_from_affine (ψ : (Fin 6 → Fin 2) → ℂ)
    (fixed : Fin 6 → ℂ) (a b a₀ b₀ : ℂ)
    (hfixed : ∀ k, k ≠ 5 → ‖fixed k‖ < (499 / 500 : ℝ))
    (ha : ‖a₀‖ < (85 / 1000 : ℝ))
    (hb : (852 / 10000 : ℝ) < ‖b₀‖)
    (haErr : ‖a - a₀‖ < (1 / 10^8 : ℝ))
    (hbErr : ‖b - b₀‖ < (1 / 10^8 : ℝ))
    (haffine : ∀ t : ℂ, EPRCertificate.generating ψ
      (fun i => (Real.sqrt 2 : ℂ) * Function.update fixed 5 t i) = a + b * t) :
    ∃ z : Fin 6 → ℂ, (∀ k, ‖z k‖ < (Real.sqrt (1 / 2))⁻¹) ∧
      EPRCertificate.generating ψ z = 0 := by
  obtain ⟨t, ht, hz⟩ := EPRCertificate.affine_zero a b a₀ b₀ ha hb haErr hbErr
  refine ⟨fun i => (Real.sqrt 2 : ℂ) * Function.update fixed 5 t i, ?_, (haffine t).trans hz⟩
  intro k
  apply EPRCertificate.scaled_radius
  show ‖Function.update fixed 5 t k‖ < (499 / 500 : ℝ)
  by_cases hk : k = 5
  · simpa [hk] using ht
  · simpa [Function.update_of_ne hk] using hfixed k hk
