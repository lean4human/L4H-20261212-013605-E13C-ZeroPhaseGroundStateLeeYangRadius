import Mathlib

open scoped BigOperators

private def coordinates {ι : Type} [DecidableEq ι]
    (i j : ι) (a b : ℂ) (k : ι) : ℂ :=
  if k = i then a else if k = j then b else 0

private theorem sum_coordinates {ι R : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid R]
    (i j : ι) (hij : i ≠ j) (a b : ℂ) (f : ι → ℂ → R) (hzero : ∀ k, f k 0 = 0) :
    (∑ k, f k (coordinates i j a b k)) = f i a + f j b := by
  calc
    _ = ∑ k ∈ ({i,j} : Finset ι), f k (coordinates i j a b k) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [coordinates, hk.1, hk.2, hzero]
    _ = _ := by simp [coordinates, hij, Ne.symm hij]

theorem EPRCertificate.atMostOneEigenvalueAbove {ι : Type} [Fintype ι] [DecidableEq ι]
    (eigenvalue : ι → ℝ) (vacuum : ι → ℂ) (c : ℝ)
    (hcut : ∀ x : ι → ℂ, (∑ k, vacuum k * x k) = 0 →
      (∑ k, eigenvalue k * ‖x k‖^2) ≤ c * (∑ k, ‖x k‖^2))
    (i : ι) (hi : c < eigenvalue i) :
    ∀ j : ι, j ≠ i → eigenvalue j ≤ c := by
  intro j hji
  have hij : i ≠ j := Ne.symm hji
  by_contra! hj
  have produce (a b : ℂ) (hvanish : vacuum i * a + vacuum j * b = 0)
      (hnonzero : a ≠ 0 ∨ b ≠ 0) : False := by
    have hplane : (∑ k, vacuum k * coordinates i j a b k) = 0 := by
      rw [sum_coordinates i j hij a b (fun k z => vacuum k * z) (fun _ => mul_zero _)]
      exact hvanish
    have h := hcut (coordinates i j a b) hplane
    rw [sum_coordinates i j hij a b (fun k z => eigenvalue k * ‖z‖^2) (by simp),
      sum_coordinates i j hij a b (fun _ z => ‖z‖^2) (by simp)] at h
    have fa : 0 ≤ (eigenvalue i - c) * ‖a‖^2 :=
      mul_nonneg (sub_nonneg.mpr hi.le) (sq_nonneg _)
    have fb : 0 ≤ (eigenvalue j - c) * ‖b‖^2 :=
      mul_nonneg (sub_nonneg.mpr hj.le) (sq_nonneg _)
    rcases hnonzero with ha | hb
    · have haPos : 0 < (eigenvalue i - c) * ‖a‖^2 :=
        mul_pos (sub_pos.mpr hi) (pow_pos (norm_pos_iff.mpr ha) 2)
      nlinarith only [h, haPos, fb]
    · have hbPos : 0 < (eigenvalue j - c) * ‖b‖^2 :=
        mul_pos (sub_pos.mpr hj) (pow_pos (norm_pos_iff.mpr hb) 2)
      nlinarith only [h, fa, hbPos]
  by_cases hvi : vacuum i = 0
  · exact produce 1 0 (by simp [hvi]) (Or.inl one_ne_zero)
  · exact produce (vacuum j) (-vacuum i) (by ring) (Or.inr (neg_ne_zero.mpr hvi))
