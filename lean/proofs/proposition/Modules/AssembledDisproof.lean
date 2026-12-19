import ActualCoefficients
import CoefficientTransfer

open scoped BigOperators

private theorem monomial_bound (config : Fin 6 → Fin 2) :
    ‖EPRCertificate.specializedMonomial EPRCertificate.fixedValues config‖ ≤ 8 := by
  have hdegree : (EPRCertificate.activeSites config).card ≤ 6 := by
    simpa using Finset.card_le_univ (EPRCertificate.activeSites config)
  have hs : 1 ≤ Real.sqrt 2 := by
    have h := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hp : Real.sqrt 2 ^ 6 = 8 := by
    calc
      Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 := by ring
      _ = _ := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have htilt : Real.sqrt 2 ^ (EPRCertificate.activeSites config).card ≤ 8 :=
    (pow_le_pow_right₀ hs hdegree).trans_eq hp
  have hprod := EPRCertificate.monomial_norm ((EPRCertificate.activeSites config).erase 5)
    EPRCertificate.fixedValues (fun i _ =>
      (EPRCertificate.fixedValues_norm i).le.trans (by norm_num))
  unfold EPRCertificate.specializedMonomial
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  simpa only [mul_one] using mul_le_mul htilt hprod (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 8)

private theorem coefficient_bound (g : EuclideanSpace ℂ (Fin 64))
    (hdist : ‖EPRCertificate.approximate - g‖ < (2 / 10^12 : ℝ))
    (last : Fin 2) :
    ‖EPRCertificate.specializedCoefficient (EPRCertificate.physical g) EPRCertificate.fixedValues last -
      EPRCertificate.specializedCoefficient (EPRCertificate.physical EPRCertificate.approximate)
        EPRCertificate.fixedValues last‖ < (1 / 10^8 : ℝ) := by
  let support : Finset (Fin 6 → Fin 2) := Finset.univ.filter (fun config => config 5 = last)
  have hcoord : ∀ config ∈ support,
      ‖EPRCertificate.physical g config - EPRCertificate.physical EPRCertificate.approximate config‖
        ≤ (2 / 10^12 : ℝ) := by
    intro config _
    rw [norm_sub_rev]
    change ‖(EPRCertificate.approximate - g) (EPRCertificate.basis.symm config)‖ ≤ _
    exact (PiLp.norm_apply_le _ _).trans hdist.le
  have h := EPRCertificate.coefficient_error support
    (EPRCertificate.physical EPRCertificate.approximate) (EPRCertificate.physical g)
    (EPRCertificate.specializedMonomial EPRCertificate.fixedValues) (2 / 10^12) 8
    hcoord (fun config _ => monomial_bound config) (by norm_num)
  have hs : support.card ≤ 64 := by simpa using Finset.card_le_univ support
  have hsReal : (support.card : ℝ) ≤ 64 := by exact_mod_cast hs
  change ‖(∑ i ∈ support, EPRCertificate.physical g i *
    EPRCertificate.specializedMonomial EPRCertificate.fixedValues i) -
    (∑ i ∈ support, EPRCertificate.physical EPRCertificate.approximate i *
      EPRCertificate.specializedMonomial EPRCertificate.fixedValues i)‖ < _
  linarith only [h, hsReal]

theorem EPRCertificate.ground_with_zero :
    ∃ (psi : (Fin 6 → Fin 2) → ℂ) (z : Fin 6 → ℂ),
      EPRCertificate.isGroundState psi ∧ (∀ k, ‖z k‖ < (Real.sqrt (1 / 2))⁻¹) ∧
        EPRCertificate.generating psi z = 0 := by
  obtain ⟨g, hdist, hground⟩ := EPRCertificate.projected_ground
  let psi := EPRCertificate.physical g
  let fixed := EPRCertificate.fixedValues
  let A := EPRCertificate.specializedCoefficient psi fixed 0
  let B := EPRCertificate.specializedCoefficient psi fixed 1
  let A0 := EPRCertificate.gaussian (EPRCertificate.affineNum 0) / (10 ^ 45 : ℂ)
  let B0 := EPRCertificate.gaussian (EPRCertificate.affineNum 1) / (10 ^ 45 : ℂ)
  have ha : ‖A - A0‖ < (1 / 10^8 : ℝ) := by
    have h := coefficient_bound g hdist 0
    rw [EPRCertificate.approximate_coefficient] at h
    exact h
  have hb : ‖B - B0‖ < (1 / 10^8 : ℝ) := by
    have h := coefficient_bound g hdist 1
    rw [EPRCertificate.approximate_coefficient] at h
    exact h
  obtain ⟨z, hinside, hz⟩ := EPRCertificate.zero_from_affine psi fixed A B A0 B0
    (fun k _ => EPRCertificate.fixedValues_norm k)
    EPRCertificate.intercept_norm EPRCertificate.slope_norm ha hb
    (EPRCertificate.generating_affine psi fixed)
  exact ⟨psi, z, hground, hinside, hz⟩
