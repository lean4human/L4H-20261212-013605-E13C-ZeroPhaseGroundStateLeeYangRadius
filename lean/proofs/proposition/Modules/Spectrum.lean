import Mathlib

open scoped BigOperators

theorem EPRCertificate.weighted_quadratic_bound {ι : Type} [Fintype ι]
    (M : ι → ι → ℝ) (w : ι → ℝ) (C : ℝ)
    (hM : ∀ i j, 0 ≤ M i j)
    (hSymm : ∀ i j, M i j = M j i)
    (hw : ∀ i, 0 < w i)
    (hrows : ∀ i, (∑ j, M i j * w j) ≤ C * w i)
    (x : ι → ℝ) :
    (∑ i, ∑ j, M i j * (x i * x j)) ≤ C * (∑ i, x i ^ 2) := by
  let charge : ι → ι → ℝ := fun i j => M i j * w j * (x i ^ 2 / w i)
  have pair (i j : ι) :
      2 * (M i j * (x i * x j)) ≤ charge i j + charge j i := by
    have hi := hw i
    have hj := hw j
    have hsq : 0 ≤ (x i * w j - x j * w i) ^ 2 := sq_nonneg _
    have hineq :
        2 * (x i * x j) * (w i * w j) ≤
          (w j ^ 2 * x i ^ 2 + w i ^ 2 * x j ^ 2) := by
      nlinarith only [hsq]
    have ham :
        2 * (x i * x j) ≤ w j * (x i ^ 2 / w i) + w i * (x j ^ 2 / w j) := by
      apply (le_div_iff₀ (mul_pos hi hj)).mpr at hineq
      convert hineq using 1
      field_simp [ne_of_gt hi, ne_of_gt hj]
    unfold charge
    rw [← hSymm i j]
    calc
      2 * (M i j * (x i * x j)) = M i j * (2 * (x i * x j)) := by ring
      _ ≤ M i j * (w j * (x i ^ 2 / w i) + w i * (x j ^ 2 / w j)) :=
        mul_le_mul_of_nonneg_left ham (hM i j)
      _ = _ := by ring
  have total :
      2 * (∑ i, ∑ j, M i j * (x i * x j)) ≤ 2 * (∑ i, ∑ j, charge i j) := by
    calc
      _ = ∑ i, ∑ j, 2 * (M i j * (x i * x j)) := by
        simp_rw [Finset.mul_sum]
      _ ≤ ∑ i, ∑ j, (charge i j + charge j i) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pair i j
      _ = _ := by
        simp_rw [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun i j => charge j i)]
        ring
  have bound (i : ι) : (∑ j, charge i j) ≤ C * x i ^ 2 := by
    have hi := hw i
    calc
      _ = (∑ j, M i j * w j) * (x i ^ 2 / w i) := by
        simp_rw [charge, Finset.sum_mul]
      _ ≤ (C * w i) * (x i ^ 2 / w i) :=
        mul_le_mul_of_nonneg_right (hrows i) (div_nonneg (sq_nonneg _) hi.le)
      _ = _ := by field_simp [ne_of_gt hi]
  have summed : (∑ i, ∑ j, charge i j) ≤ C * (∑ i, x i ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => bound i
  linarith
