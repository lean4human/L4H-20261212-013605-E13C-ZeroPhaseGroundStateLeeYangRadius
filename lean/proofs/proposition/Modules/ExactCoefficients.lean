import RationalComplex

open scoped BigOperators

namespace EPRCertificate

theorem gaussian_add (a b : ℤ × ℤ) : gaussian (complexAdd a b) = gaussian a + gaussian b := by
  apply Complex.ext <;> simp [gaussian, complexAdd]

theorem gaussian_mul (a b : ℤ × ℤ) : gaussian (complexMul a b) = gaussian a * gaussian b := by
  apply Complex.ext <;> simp [gaussian, complexMul, Complex.mul_re, Complex.mul_im]

theorem gaussian_scale (k : ℤ) (a : ℤ × ℤ) :
    gaussian (k * a.1, k * a.2) = (k : ℂ) * gaussian a := by
  apply Complex.ext <;> simp [gaussian, Complex.mul_re, Complex.mul_im]

private theorem gaussian_fold_sum (xs : List ℕ) (f : ℕ → ℤ × ℤ) (a : ℤ × ℤ) :
    gaussian (xs.foldl (fun acc i => complexAdd acc (f i)) a) =
    gaussian a + (xs.map fun i => gaussian (f i)).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons i xs ih => simp [ih, gaussian_add, add_assoc]

noncomputable def exactFixed (i : ℕ) : ℂ :=
  gaussian (if i < 2 then centerNum else leafNum) / (10 ^ 6 : ℂ)

def fixedFactor (state i : ℕ) : ℤ × ℤ :=
  if bit state i = 0 then (1000000, 0) else if i < 2 then centerNum else leafNum

private theorem gaussian_fold_product (xs : List ℕ) (f : ℕ → ℤ × ℤ) (a : ℤ × ℤ) :
    gaussian (xs.foldl (fun acc i => complexMul acc (f i)) a) =
    gaussian a * (xs.map fun i => gaussian (f i)).prod := by
  induction xs generalizing a with
  | nil => simp
  | cons i xs ih => simp [ih, gaussian_mul, mul_assoc]

theorem gaussian_fixedFactor (state i : ℕ) :
    gaussian (fixedFactor state i) = (10 ^ 6 : ℂ) *
      (if bit state i = 0 then 1 else exactFixed i) := by
  unfold fixedFactor exactFixed
  split_ifs <;> apply Complex.ext <;> norm_num [gaussian] <;> ring

theorem gaussian_monomial (state : ℕ) :
    gaussian (monomialNum state) = (10 ^ 30 : ℂ) *
      ((List.range 5).map fun i => if bit state i = 0 then 1 else exactFixed i).prod := by
  change gaussian ((List.range 5).foldl (fun acc i => complexMul acc (fixedFactor state i)) (1, 0)) = _
  rw [gaussian_fold_product]
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, gaussian_fixedFactor]
  rw [show gaussian (1, 0) = 1 by apply Complex.ext <;> simp [gaussian], one_mul]
  ring

def hammingWeight (state : ℕ) : ℕ := (vertices.map (bit state)).sum

noncomputable def coefficientTerm (state : ℕ) : ℂ :=
  (amplitude state : ℂ) / (10 ^ 15 : ℂ) * (2 : ℂ) ^ (hammingWeight state / 2) *
    ((List.range 5).map fun i => if bit state i = 0 then 1 else exactFixed i).prod

def numeratorTerm (lastBit state : ℕ) : ℤ × ℤ :=
  if bit state 5 = lastBit then
    let scale : ℤ := (amplitude state * 2 ^ (hammingWeight state / 2) : ℕ)
    let monomial := monomialNum state
    (scale * monomial.1, scale * monomial.2)
  else (0, 0)

theorem affine_eq_sum (lastBit : ℕ) :
    gaussian (affineNum lastBit) / (10 ^ 45 : ℂ) =
      (states.map fun state => if bit state 5 = lastBit then coefficientTerm state else 0).sum := by
  have hfold : affineNum lastBit = states.foldl
      (fun acc state => complexAdd acc (numeratorTerm lastBit state)) (0, 0) := by
    unfold affineNum
    congr 1
    funext acc state
    unfold numeratorTerm
    split <;> simp [hammingWeight, complexAdd]
  rw [hfold, gaussian_fold_sum, show gaussian (0, 0) = 0 by apply Complex.ext <;> simp [gaussian], zero_add]
  rw [div_eq_mul_inv, ← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro state _
  unfold numeratorTerm coefficientTerm
  split
  · rw [gaussian_scale, gaussian_monomial]
    push_cast
    ring
  · have hz : gaussian (0, 0) = 0 := by apply Complex.ext <;> simp [gaussian]
    simp [hz]

end EPRCertificate
