import ModelBridge
import EigenSeparation
import ComplexSpectrum

open Matrix
open scoped BigOperators InnerProductSpace

private theorem sum_list_range {R : Type} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem EPRCertificate.entry_symm (i j : ℕ) :
    EPRCertificate.entry i j = EPRCertificate.entry j i := by
  unfold EPRCertificate.entry
  congr 1
  apply List.map_congr_left
  intro p _
  rcases p with ⟨a,b⟩
  have hall : (EPRCertificate.vertices.all fun k =>
      k == a || k == b || EPRCertificate.bit i k == EPRCertificate.bit j k) =
      (EPRCertificate.vertices.all fun k =>
      k == a || k == b || EPRCertificate.bit j k == EPRCertificate.bit i k) := by
    congr 1
    funext k
    rw [BEq.comm (a := EPRCertificate.bit i k) (b := EPRCertificate.bit j k)]
  unfold EPRCertificate.edgeEntry
  dsimp
  rw [hall, Bool.and_comm (decide (EPRCertificate.bit i a = EPRCertificate.bit i b))
    (decide (EPRCertificate.bit j a = EPRCertificate.bit j b))]
  split
  · congr 1
    omega
  · rfl

noncomputable def EPRCertificate.K : Matrix (Fin 64) (Fin 64) ℂ :=
  fun i j => (EPRCertificate.entry i.val j.val : ℂ) / 4

theorem EPRCertificate.K_hermitian : EPRCertificate.K.IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, EPRCertificate.K, EPRCertificate.entry_symm i.val j.val]

private def deletedVacuum (i j : Fin 64) : ℝ :=
  if i = 0 ∨ j = 0 then 0 else (EPRCertificate.entry i.val j.val : ℝ)

private theorem weightedRowsReal (i : Fin 64) :
    (∑ j : Fin 64, deletedVacuum i j * max 1 (EPRCertificate.weight j.val : ℝ)) ≤
      19 * max 1 (EPRCertificate.weight i.val : ℝ) := by
  have positive (k : Fin 64) (hk : k ≠ 0) : 1 ≤ (EPRCertificate.weight k.val : ℝ) := by
    have hv : k.val ≠ 0 := fun h => hk (Fin.ext h)
    simp [EPRCertificate.weight,hv]
  by_cases hi : i = 0
  · simp [deletedVacuum, hi]
  rw [max_eq_right (positive i hi)]
  have row : (∑ j : Fin 64, deletedVacuum i j * max 1 (EPRCertificate.weight j.val : ℝ)) =
      (EPRCertificate.weightedRow i.val : ℝ) := by
    unfold EPRCertificate.weightedRow EPRCertificate.states
    rw [sum_list_range, ← Fin.sum_univ_eq_sum_range]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = 0
    · simp [deletedVacuum, hj, EPRCertificate.weight]
    · simp [deletedVacuum, hi, hj, max_eq_right (positive j hj)]
  rw [row]
  exact_mod_cast of_decide_eq_true (List.all_eq_true.mp EPRCertificate.weightedRows i.val (by
    have h : EPRCertificate.states.drop 1 = (List.range 64).filter (· ≠ 0) := by decide
    rw [h, List.mem_filter]
    refine ⟨List.mem_range.mpr i.isLt, ?_⟩
    simpa using fun hp : i.val = 0 => hi (Fin.ext hp)))

private theorem cut (x : EuclideanSpace ℂ (Fin 64)) (hx : x 0 = 0) :
    (⟪x, Matrix.toEuclideanLin EPRCertificate.K x⟫_ℂ).re ≤ (19 / 4 : ℝ) * ‖x‖^2 := by
  have hM : ∀ i j, 0 ≤ deletedVacuum i j := by
    intro i j
    unfold deletedVacuum
    split <;> positivity
  have hSymm : ∀ i j, deletedVacuum i j = deletedVacuum j i := by
    intro i j
    simp [deletedVacuum, or_comm, EPRCertificate.entry_symm i.val j.val]
  have hb := EPRCertificate.weighted_complex_quadratic_bound deletedVacuum
    (fun i => max 1 (EPRCertificate.weight i.val : ℝ)) 19 hM hSymm (fun _ => by positivity)
    weightedRowsReal (fun i => x i)
  have eq :
      4 * (⟪x, Matrix.toEuclideanLin EPRCertificate.K x⟫_ℂ).re =
        (∑ i, ∑ j, (deletedVacuum i j : ℂ) * (star (x i) * x j)).re := by
    have scale (z : ℂ) : ((4 : ℂ) * z).re = 4 * z.re := by simp [Complex.mul_re]
    rw [EuclideanSpace.inner_eq_star_dotProduct, ← scale]
    change ((4 : ℂ) * ((EPRCertificate.K *ᵥ x.ofLp) ⬝ᵥ star x.ofLp)).re = _
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, Pi.star_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hi : i = 0
    · simp [hi, hx, deletedVacuum]
    by_cases hj : j = 0
    · simp [hj, hx, deletedVacuum]
    simp [EPRCertificate.K, deletedVacuum, hi, hj]
    ring
  rw [← eq, ← EuclideanSpace.norm_sq_eq x] at hb
  linarith

theorem EPRCertificate.concreteSeparation :
    ∃ top : Fin 64, (19 / 4 : ℝ) < EPRCertificate.K_hermitian.eigenvalues top ∧
      ∀ i : Fin 64, i ≠ top →
        EPRCertificate.K_hermitian.eigenvalues i ≤ (19 / 4 : ℝ) := by
  let T := Matrix.toEuclideanLin EPRCertificate.K
  let test : EuclideanSpace ℂ (Fin 64) := EuclideanSpace.single 0 1
  let coord : EuclideanSpace ℂ (Fin 64) →ₗ[ℂ] ℂ :=
    (LinearMap.proj (0 : Fin 64)).comp (WithLp.linearEquiv 2 ℂ (Fin 64 → ℂ)).toLinearMap
  have heig (i : Fin 64) :
      T (EPRCertificate.K_hermitian.eigenvectorBasis i) =
        (EPRCertificate.K_hermitian.eigenvalues i : ℂ) •
          EPRCertificate.K_hermitian.eigenvectorBasis i := by
    apply WithLp.ofLp_injective
    exact EPRCertificate.K_hermitian.mulVec_eigenvectorBasis i
  refine EPRCertificate.separation_of_hyperplane _ T _ heig coord (19 / 4) cut test ?_
  have ht : ‖test‖ = 1 := by simp [test]
  have he : (⟪test,T test⟫_ℂ).re = 5 := by
    rw [show test = EuclideanSpace.single 0 1 from rfl, EuclideanSpace.inner_single_left]
    change ((starRingEnd ℂ) 1 * (EPRCertificate.K *ᵥ Pi.single 0 1) 0).re = 5
    simp [EPRCertificate.K, EPRCertificate.vacuum]
    norm_num
  rw [ht, he]
  norm_num
