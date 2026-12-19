import Mathlib

open scoped BigOperators

/-- Compare two coefficients of the same polynomial specialization, using a bound on
    each vector coordinate and a bound on the monomial multiplying that coordinate. -/
theorem EPRCertificate.coefficient_error {ι : Type} (support : Finset ι)
    (approximate exactVector monomial : ι → ℂ) (coordinateError monomialBound : ℝ)
    (hcoordinate : ∀ i ∈ support, ‖exactVector i - approximate i‖ ≤ coordinateError)
    (hmonomial : ∀ i ∈ support, ‖monomial i‖ ≤ monomialBound)
    (hnonneg : 0 ≤ coordinateError) :
    ‖(∑ i ∈ support, exactVector i * monomial i) -
       (∑ i ∈ support, approximate i * monomial i)‖ ≤
       (support.card : ℝ) * (coordinateError * monomialBound) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ support, ‖exactVector i * monomial i - approximate i * monomial i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ support, coordinateError * monomialBound := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← sub_mul, norm_mul]
      exact mul_le_mul (hcoordinate i hi) (hmonomial i hi) (norm_nonneg _) hnonneg
    _ = _ := by simp

/-- A product of fixed coordinates of norm at most one has norm at most one. -/
theorem EPRCertificate.monomial_norm {ι : Type} (support : Finset ι) (z : ι → ℂ)
    (hz : ∀ i ∈ support, ‖z i‖ ≤ 1) : ‖∏ i ∈ support, z i‖ ≤ 1 := by
  rw [norm_prod]
  simpa using (Finset.prod_le_prod₀ (f := fun i => ‖z i‖) (g := fun _ => (1 : ℝ)) (fun i _ => norm_nonneg (z i)) hz)

/-- Sixty-four coordinates, even if none are dropped when extracting a coefficient,
    suffice for the strict perturbation budget used in the affine root argument. -/
theorem EPRCertificate.six_site_coefficient_error (support : Finset (Fin 64))
    (approximate exactVector monomial : Fin 64 → ℂ)
    (hcoordinate : ∀ i ∈ support, ‖exactVector i - approximate i‖ ≤ (2 / 10^12 : ℝ))
    (hmonomial : ∀ i ∈ support, ‖monomial i‖ ≤ 8) :
    ‖(∑ i ∈ support, exactVector i * monomial i) -
       (∑ i ∈ support, approximate i * monomial i)‖ < (1 / 10^8 : ℝ) := by
  have h := EPRCertificate.coefficient_error support approximate exactVector monomial
    (2 / 10^12) 8 hcoordinate hmonomial (by norm_num)
  have hc : support.card ≤ 64 := by
    simpa using (Finset.card_le_univ support)
  have hc' : (support.card : ℝ) ≤ 64 := by exact_mod_cast hc
  linarith only [h, hc']
