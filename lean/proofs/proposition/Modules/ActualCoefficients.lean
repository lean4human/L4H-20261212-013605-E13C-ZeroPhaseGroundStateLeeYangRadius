import AffineSpecialization
import CoefficientTransfer
import ExactCoefficients
import PhysicalGround

open scoped BigOperators

namespace EPRCertificate

private theorem sum_range_list {R : Type} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem prod_range_list {R : Type} [CommMonoid R] (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.prod_range_succ, ih]

noncomputable def fixedValues (i : Fin 6) : ℂ := exactFixed i.val

theorem fixedValues_norm (i : Fin 6) : ‖fixedValues i‖ < (499 / 500 : ℝ) := by
  unfold fixedValues exactFixed
  split
  · exact center_norm
  · exact leaf_norm

private theorem bit_is_one (i : Fin 64) (j : Fin 6) :
    basis i j = 1 ↔ bit i.val j.val ≠ 0 := by
  have hb := basis_bit i j
  have h : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases h (basis i j) with he | he <;> simp [he, ← hb]

private theorem coefficient_monomial (i : Fin 64) :
    ((activeSites (basis i)).erase 5).prod fixedValues =
      ((List.range 5).map fun j => if bit i.val j = 0 then 1 else exactFixed j).prod := by
  rw [prod_range_list]
  simp only [← ite_not (bit i.val _ = 0)]
  rw [← Finset.prod_filter]
  apply Finset.prod_bij (fun j _ => j.val)
  · intro j hj
    simp only [Finset.mem_erase, activeSites, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, (bit_is_one i j).1 hj.2⟩
    have hne : j.val ≠ 5 := by
      intro hval
      exact hj.1 (Fin.ext hval)
    omega
  · intro j _ k _ he
    exact Fin.ext he
  · intro b hb
    obtain ⟨hsmall, hbit⟩ := Finset.mem_filter.mp hb
    have hlt := Finset.mem_range.mp hsmall
    let j : Fin 6 := ⟨b, by omega⟩
    refine ⟨j, ?_, rfl⟩
    simp only [Finset.mem_erase, activeSites, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, (bit_is_one i j).2 hbit⟩
    intro hj
    have he := congrArg Fin.val hj
    change b = 5 at he
    omega
  · intro j _
    rfl

private theorem hamming_card (i : Fin 64) :
    (activeSites (basis i)).card = hammingWeight i.val := by
  have certificate : ∀ j : Fin 64, (activeSites (basis j)).card = hammingWeight j.val := by
    decide +kernel
  exact certificate i

private theorem parity_of_approximate (i : Fin 64) :
    amplitude i.val = 0 ∨ hammingWeight i.val % 2 = 0 := by
  have certificate : ∀ j : Fin 64, amplitude j.val = 0 ∨ hammingWeight j.val % 2 = 0 := by
    decide +kernel
  exact certificate i

private theorem sqrt_two_even (w : ℕ) (hw : w % 2 = 0) :
    (Real.sqrt 2 : ℂ) ^ w = (2 : ℂ) ^ (w / 2) := by
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  conv_lhs => rw [show w = 2 * (w / 2) by omega]
  rw [pow_mul, h]

private theorem term_corresponds (i : Fin 64) :
    physical approximate (basis i) * specializedMonomial fixedValues (basis i) =
      coefficientTerm i.val := by
  unfold coefficientTerm specializedMonomial
  rw [coefficient_monomial, hamming_card]
  simp only [physical, Equiv.symm_apply_apply, approximate]
  rcases parity_of_approximate i with hzero | heven
  · simp [hzero]
  · rw [sqrt_two_even _ heven]
    ring

theorem approximate_coefficient (last : Fin 2) :
    specializedCoefficient (physical approximate) fixedValues last =
      gaussian (affineNum last.val) / (10 ^ 45 : ℂ) := by
  rw [affine_eq_sum]
  unfold states specializedCoefficient
  rw [sum_range_list, ← Fin.sum_univ_eq_sum_range, Finset.sum_filter]
  symm
  apply Fintype.sum_equiv basis
  intro i
  have hb : (basis i (5 : Fin 6)).val = bit i.val 5 := basis_bit i ⟨5, by decide⟩
  have heq : bit i.val 5 = last.val ↔ basis i 5 = last := by
    rw [← hb]
    exact Fin.val_inj
  by_cases h : basis i 5 = last
  · simp only [h, ite_true, heq.mpr h]
    exact (term_corresponds i).symm
  · have hb' : ¬ bit i.val 5 = last.val := fun he => h (heq.mp he)
    simp [h, hb']

end EPRCertificate
