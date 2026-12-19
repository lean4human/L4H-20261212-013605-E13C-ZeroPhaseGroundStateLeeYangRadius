import Spectrum

open scoped BigOperators

theorem EPRCertificate.weighted_complex_quadratic_bound {ι : Type} [Fintype ι]
    (M : ι → ι → ℝ) (w : ι → ℝ) (C : ℝ)
    (hM : ∀ i j, 0 ≤ M i j)
    (hSymm : ∀ i j, M i j = M j i)
    (hw : ∀ i, 0 < w i)
    (hrows : ∀ i, (∑ j, M i j * w j) ≤ C * w i)
    (x : ι → ℂ) :
    (∑ i, ∑ j, (M i j : ℂ) * (star (x i) * x j)).re ≤ C * (∑ i, ‖x i‖^2) := by
  have hre := EPRCertificate.weighted_quadratic_bound M w C hM hSymm hw hrows (fun i => (x i).re)
  have him := EPRCertificate.weighted_quadratic_bound M w C hM hSymm hw hrows (fun i => (x i).im)
  have hleft (i j : ι) :
      ((M i j : ℂ) * (star (x i) * x j)).re =
        M i j * ((x i).re * (x j).re) + M i j * ((x i).im * (x j).im) := by
    simp [Complex.mul_re]
    ring
  have hright (i : ι) : ‖x i‖^2 = (x i).re ^ 2 + (x i).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  simp_rw [Complex.re_sum, hleft, hright, Finset.sum_add_distrib, mul_add]
  exact add_le_add hre him
