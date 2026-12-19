import Mathlib

theorem EPRCertificate.affine_zero
    (a b a₀ b₀ : ℂ)
    (ha : ‖a₀‖ < (85 / 1000 : ℝ))
    (hb : (852 / 10000 : ℝ) < ‖b₀‖)
    (haErr : ‖a - a₀‖ < (1 / 10^8 : ℝ))
    (hbErr : ‖b - b₀‖ < (1 / 10^8 : ℝ)) :
    ∃ z : ℂ, ‖z‖ < (499 / 500 : ℝ) ∧ a + b * z = 0 := by
  have ha' : ‖a‖ < (85 / 1000 + 1 / 10^8 : ℝ) := by
    have ht := norm_add_le (a - a₀) a₀
    rw [sub_add_cancel] at ht
    linarith only [ht, ha, haErr]
  have hb' : (852 / 10000 - 1 / 10^8 : ℝ) < ‖b‖ := by
    have ht := norm_add_le (b₀ - b) b
    rw [sub_add_cancel, norm_sub_rev] at ht
    linarith only [ht, hb, hbErr]
  have hbPos : 0 < ‖b‖ :=
    lt_trans (by norm_num : 0 < (852 / 10000 - 1 / 10^8 : ℝ)) hb'
  have hbNe : b ≠ 0 := norm_pos_iff.mp hbPos
  refine ⟨-a / b, ?_, ?_⟩
  · rw [norm_div, norm_neg, div_lt_iff₀ hbPos]
    linarith only [ha', hb']
  · field_simp [hbNe]
    ring
