import Minmax
import Residual

open scoped BigOperators InnerProductSpace

private theorem energy_coordinates
    {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : OrthonormalBasis ι ℂ E) (T : E →ₗ[ℂ] E) (eigenvalue : ι → ℝ)
    (hT : ∀ i, T (b i) = (eigenvalue i : ℂ) • b i) (x : E) :
    (⟪x, T x⟫_ℂ).re = ∑ i, eigenvalue i * ‖b.repr x i‖^2 := by
  rw [← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply,
    EPRCertificate.eigen_coordinates b T eigenvalue hT]
  apply Finset.sum_congr rfl
  intro i _
  change ((eigenvalue i : ℂ) * b.repr x i * (starRingEnd ℂ) (b.repr x i)).re = _
  rw [mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem EPRCertificate.separation_of_hyperplane
    {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : OrthonormalBasis ι ℂ E) (T : E →ₗ[ℂ] E) (eigenvalue : ι → ℝ)
    (hT : ∀ i, T (b i) = (eigenvalue i : ℂ) • b i)
    (vacuum : E →ₗ[ℂ] ℂ) (c : ℝ)
    (hcut : ∀ x : E, vacuum x = 0 → (⟪x,T x⟫_ℂ).re ≤ c * ‖x‖^2)
    (test : E) (htest : c * ‖test‖^2 < (⟪test,T test⟫_ℂ).re) :
    ∃ top, c < eigenvalue top ∧ ∀ i, i ≠ top → eigenvalue i ≤ c := by
  have above : ∃ i, c < eigenvalue i := by
    by_contra! hn
    have hle := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => mul_le_mul_of_nonneg_right (hn i) (sq_nonneg ‖b.repr test i‖))
    rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, b.repr.norm_map,
      ← energy_coordinates b T eigenvalue hT] at hle
    exact (not_lt_of_ge hle) htest
  obtain ⟨top, htop⟩ := above
  refine ⟨top, htop, ?_⟩
  apply EPRCertificate.atMostOneEigenvalueAbove eigenvalue (fun k => vacuum (b k)) c _ top htop
  intro x hx
  let v := b.repr.symm (WithLp.toLp 2 x)
  have hrepr : b.repr v = WithLp.toLp 2 x := by simp [v]
  have hvac : vacuum v = 0 := by
    change vacuum (b.repr.symm (WithLp.toLp 2 x)) = 0
    rw [← b.sum_repr_symm, map_sum]
    simpa [smul_eq_mul, mul_comm] using hx
  have h := hcut v hvac
  rw [energy_coordinates b T eigenvalue hT,
    ← b.repr.norm_map v, EuclideanSpace.norm_sq_eq, hrepr] at h
  exact h
