import Mathlib

open scoped BigOperators

theorem EPRCertificate.eigen_coordinates
    {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : OrthonormalBasis ι ℂ E) (T : E →ₗ[ℂ] E) (eigenvalue : ι → ℝ)
    (hT : ∀ i, T (b i) = (eigenvalue i : ℂ) • b i) (x : E) (i : ι) :
    b.repr (T x) i = (eigenvalue i : ℂ) * b.repr x i := by
  have hTx : T x = ∑ j, b.repr x j • T (b j) := by
    simp only [← map_smul, ← map_sum, b.sum_repr]
  rw [hTx]
  simp only [map_sum, map_smul, hT, OrthonormalBasis.repr_self]
  simp [Pi.single_apply, mul_comm]

theorem EPRCertificate.residual_projection_bound
    {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : OrthonormalBasis ι ℂ E) (T : E →ₗ[ℂ] E) (eigenvalue : ι → ℝ)
    (hT : ∀ i, T (b i) = (eigenvalue i : ℂ) • b i)
    (x : E) (top : ι) (μ ε : ℝ) (hε : 0 < ε)
    (hgap : ∀ i, i ≠ top → ε ≤ |eigenvalue i - μ|) :
    ε * ‖x - b.repr x top • b top‖ ≤ ‖T x - (μ : ℂ) • x‖ := by
  rw [← sq_le_sq₀ (mul_nonneg hε.le (norm_nonneg _)) (norm_nonneg _), mul_pow]
  rw [← b.repr.norm_map (x - b.repr x top • b top), EuclideanSpace.norm_sq_eq,
    ← b.repr.norm_map (T x - (μ : ℂ) • x), EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [map_sub, map_smul, OrthonormalBasis.repr_self, PiLp.sub_apply, PiLp.smul_apply,
    PiLp.single_apply, EPRCertificate.eigen_coordinates b T eigenvalue hT, smul_eq_mul]
  by_cases hit : i = top
  · subst i
    simp
  · simp only [ite_eq_right hit, mul_zero, sub_zero]
    rw [← sub_mul, norm_mul, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ hε.le (hgap i hit) _
