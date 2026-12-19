import RadiusScale

open scoped BigOperators

def EPRCertificate.activeSites (config : Fin 6 → Fin 2) : Finset (Fin 6) :=
  Finset.univ.filter (fun i => config i = 1)

noncomputable def EPRCertificate.specializedMonomial
    (fixed : Fin 6 → ℂ) (config : Fin 6 → Fin 2) : ℂ :=
  (Real.sqrt 2 : ℂ) ^ (EPRCertificate.activeSites config).card *
    ((EPRCertificate.activeSites config).erase 5).prod fixed

noncomputable def EPRCertificate.specializedCoefficient
    (ψ : (Fin 6 → Fin 2) → ℂ) (fixed : Fin 6 → ℂ) (last : Fin 2) : ℂ :=
  ∑ config ∈ Finset.univ.filter (fun config => config 5 = last),
    ψ config * EPRCertificate.specializedMonomial fixed config

private theorem prod_update (s : Finset (Fin 6)) (fixed : Fin 6 → ℂ) (t : ℂ) :
    s.prod (Function.update fixed 5 t) = (s.erase 5).prod fixed *
      (if 5 ∈ s then t else 1) := by
  have hEq : (s.erase 5).prod (Function.update fixed 5 t) = (s.erase 5).prod fixed := by
    refine Finset.prod_congr rfl fun i hi => ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hi) t fixed
  by_cases hs : 5 ∈ s
  · rw [← Finset.prod_erase_mul _ _ hs, hEq, Function.update_self, ite_eq_left hs]
  · rw [ite_eq_right hs, mul_one, ← hEq, Finset.erase_eq_of_notMem hs]

theorem EPRCertificate.generating_affine (ψ : (Fin 6 → Fin 2) → ℂ) (fixed : Fin 6 → ℂ)
    (t : ℂ) :
    EPRCertificate.generating ψ (fun i => (Real.sqrt 2 : ℂ) * Function.update fixed 5 t i) =
      EPRCertificate.specializedCoefficient ψ fixed 0 +
        EPRCertificate.specializedCoefficient ψ fixed 1 * t := by
  rw [EPRCertificate.generating_scale]
  unfold EPRCertificate.specializedCoefficient
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun config _ => ?_
  change ψ config * (Real.sqrt 2 : ℂ) ^ (EPRCertificate.activeSites config).card *
      (EPRCertificate.activeSites config).prod (Function.update fixed 5 t) = _
  rw [prod_update]
  have hbinary : config 5 = 0 ∨ config 5 = 1 := by
    have hf : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    exact hf (config 5)
  rcases hbinary with hzero | hone
  · simp [EPRCertificate.activeSites, EPRCertificate.specializedMonomial, hzero, mul_assoc]
  · simp [EPRCertificate.activeSites, EPRCertificate.specializedMonomial, hone, mul_assoc]
