import ConcreteSpectrum

open Matrix
open scoped BigOperators InnerProductSpace

noncomputable def EPRCertificate.approximate : EuclideanSpace ℂ (Fin 64) :=
  WithLp.toLp 2 (fun i => (EPRCertificate.amplitude i.val : ℂ) / 10^15)

noncomputable def EPRCertificate.energyEstimate : ℝ := (539109343678406 : ℝ) / 10^14

private theorem sum_list_range {R : Type} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem residual_coordinate (i : Fin 64) :
    ((Matrix.toEuclideanLin EPRCertificate.K) EPRCertificate.approximate -
      (EPRCertificate.energyEstimate : ℂ) • EPRCertificate.approximate) i =
      (EPRCertificate.residual i.val : ℂ) / (4 * 10^29) := by
  change (EPRCertificate.K *ᵥ EPRCertificate.approximate.ofLp) i -
    (EPRCertificate.energyEstimate : ℂ) * EPRCertificate.approximate i = _
  unfold EPRCertificate.residual EPRCertificate.states
  rw [sum_list_range, ← Fin.sum_univ_eq_sum_range]
  push_cast
  simp [Matrix.mulVec, dotProduct, EPRCertificate.K, EPRCertificate.approximate,
    EPRCertificate.energyEstimate]
  simp only [div_mul_div_comm, ← Finset.sum_div]
  ring

theorem EPRCertificate.residual_small :
    ‖(Matrix.toEuclideanLin EPRCertificate.K) EPRCertificate.approximate -
      (EPRCertificate.energyEstimate : ℂ) • EPRCertificate.approximate‖ < (1 / 10^12 : ℝ) := by
  let R := (Matrix.toEuclideanLin EPRCertificate.K) EPRCertificate.approximate -
      (EPRCertificate.energyEstimate : ℂ) • EPRCertificate.approximate
  change ‖R‖ < _
  apply (sq_lt_sq₀ (norm_nonneg R) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ i, ‖((Matrix.toEuclideanLin EPRCertificate.K) EPRCertificate.approximate -
    (EPRCertificate.energyEstimate : ℂ) • EPRCertificate.approximate) i‖^2) < _
  simp_rw [residual_coordinate, norm_div, div_pow, Complex.norm_intCast, sq_abs]
  norm_num
  rw [← Finset.sum_div, div_lt_iff₀ (by positivity)]
  have h := EPRCertificate.residualBound
  rw [EPRCertificate.states, sum_list_range, ← Fin.sum_univ_eq_sum_range] at h
  have h' : (((∑ i : Fin 64, EPRCertificate.residual i.val ^ 2 : ℤ) : ℝ)) <
      (((16 * 10^34 : ℤ) : ℝ)) := by exact_mod_cast h
  push_cast at h'
  linarith only [h']

theorem EPRCertificate.top_projection :
    ∃ (top : Fin 64)
      (g : EuclideanSpace ℂ (Fin 64)),
      g ≠ 0 ∧ ‖EPRCertificate.approximate - g‖ < (2 / 10^12 : ℝ) ∧
      (Matrix.toEuclideanLin EPRCertificate.K) g =
        (EPRCertificate.K_hermitian.eigenvalues top : ℂ) • g ∧
      ∀ i : Fin 64, EPRCertificate.K_hermitian.eigenvalues i ≤
        EPRCertificate.K_hermitian.eigenvalues top := by
  obtain ⟨top, ht, hrest⟩ := EPRCertificate.concreteSeparation
  let b := EPRCertificate.K_hermitian.eigenvectorBasis
  let T := Matrix.toEuclideanLin EPRCertificate.K
  let g := b.repr EPRCertificate.approximate top • b top
  have heig (i : Fin 64) :
      T (b i) = (EPRCertificate.K_hermitian.eigenvalues i : ℂ) • b i := by
    apply WithLp.ofLp_injective
    exact EPRCertificate.K_hermitian.mulVec_eigenvectorBasis i
  have hgap (i : Fin 64) (hi : i ≠ top) :
      (1 / 2 : ℝ) ≤ |EPRCertificate.K_hermitian.eigenvalues i - EPRCertificate.energyEstimate| := by
    have hEi := hrest i hi
    have hNum : (19 / 4 : ℝ) + 1 / 2 < EPRCertificate.energyEstimate := by
      norm_num [EPRCertificate.energyEstimate]
    have hNeg : EPRCertificate.K_hermitian.eigenvalues i - EPRCertificate.energyEstimate ≤ 0 := by
      linarith
    rw [abs_of_nonpos hNeg]
    linarith
  have habove := EPRCertificate.residual_projection_bound b T _ heig
    EPRCertificate.approximate top EPRCertificate.energyEstimate (1 / 2) (by norm_num) hgap
  have hdist : ‖EPRCertificate.approximate - g‖ < (2 / 10^12 : ℝ) := by
    have hs := EPRCertificate.residual_small
    change (1 / 2 : ℝ) * ‖EPRCertificate.approximate - g‖ ≤
      ‖T EPRCertificate.approximate -
        (EPRCertificate.energyEstimate : ℂ) • EPRCertificate.approximate‖ at habove
    linarith
  refine ⟨top, g, ?_, hdist, ?_, ?_⟩
  · intro hg
    have h1 : ‖EPRCertificate.approximate 0‖ ≤ ‖EPRCertificate.approximate‖ :=
      PiLp.norm_apply_le _ _
    have h0 : ‖EPRCertificate.approximate 0‖ = 1 := by
      norm_num [EPRCertificate.approximate, EPRCertificate.amplitude, EPRCertificate.bit]
    rw [hg, sub_zero] at hdist
    linarith
  · change T (b.repr EPRCertificate.approximate top • b top) =
      (EPRCertificate.K_hermitian.eigenvalues top : ℂ) • (b.repr EPRCertificate.approximate top • b top)
    simp only [map_smul, heig, smul_smul, mul_comm]
  · intro i
    by_cases hi : i = top
    · rw [hi]
    exact (hrest i hi).trans ht.le
