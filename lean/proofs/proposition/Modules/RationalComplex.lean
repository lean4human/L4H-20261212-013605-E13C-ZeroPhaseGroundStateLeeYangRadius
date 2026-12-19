import Mathlib
import FiniteCertificate

namespace EPRCertificate

def gaussian (a : ℤ × ℤ) : ℂ := ⟨a.1, a.2⟩

theorem sq_norm_gaussian (a : ℤ × ℤ) : ‖gaussian a‖ ^ 2 = (squareNorm a : ℝ) := by
  rw [Complex.sq_norm]
  simp [gaussian, squareNorm, Complex.normSq_apply, pow_two]

theorem sq_norm_normalized (a : ℤ × ℤ) (scale : ℝ) (hscale : 0 < scale) :
    ‖gaussian a / (scale : ℂ)‖ ^ 2 = (squareNorm a : ℝ) / scale ^ 2 := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale, div_pow, sq_norm_gaussian]

theorem center_norm : ‖gaussian centerNum / (10 ^ 6 : ℂ)‖ < (499 / 500 : ℝ) := by
  have h : (squareNorm centerNum : ℝ) * 500^2 < 499^2 * 10^12 := by
    exact_mod_cast centerBound
  have hs := sq_norm_normalized centerNum (10 ^ 6) (by norm_num)
  simp only [Complex.ofReal_pow, Complex.ofReal_ofNat] at hs
  apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [hs]
  norm_num at h ⊢
  linarith

theorem leaf_norm : ‖gaussian leafNum / (10 ^ 6 : ℂ)‖ < (499 / 500 : ℝ) := by
  have h : (squareNorm leafNum : ℝ) * 500^2 < 499^2 * 10^12 := by
    exact_mod_cast leafBound
  have hs := sq_norm_normalized leafNum (10 ^ 6) (by norm_num)
  simp only [Complex.ofReal_pow, Complex.ofReal_ofNat] at hs
  apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [hs]
  norm_num at h ⊢
  linarith

theorem intercept_norm : ‖gaussian (affineNum 0) / (10 ^ 45 : ℂ)‖ < (85 / 1000 : ℝ) := by
  have h : (squareNorm (affineNum 0) : ℝ) < 85^2 * 10^84 := by
    exact_mod_cast interceptBound
  have hs := sq_norm_normalized (affineNum 0) (10 ^ 45) (by norm_num)
  simp only [Complex.ofReal_pow, Complex.ofReal_ofNat] at hs
  apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [hs]
  norm_num at h ⊢
  linarith

theorem slope_norm : (852 / 10000 : ℝ) < ‖gaussian (affineNum 1) / (10 ^ 45 : ℂ)‖ := by
  have h : (852^2 * 10^82 : ℝ) < squareNorm (affineNum 1) := by
    exact_mod_cast slopeBound
  have hs := sq_norm_normalized (affineNum 1) (10 ^ 45) (by norm_num)
  simp only [Complex.ofReal_pow, Complex.ofReal_ofNat] at hs
  apply (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mp
  rw [hs]
  norm_num at h ⊢
  linarith

end EPRCertificate
