import GroundProjection
import TargetBridge

open Matrix
open scoped BigOperators

def EPRCertificate.physical (v : EuclideanSpace ℂ (Fin 64)) :
    (Fin 6 → Fin 2) → ℂ :=
  fun x => v (EPRCertificate.basis.symm x)

private theorem physical_action (v : EuclideanSpace ℂ (Fin 64)) (i : Fin 64) :
    (∑ x, EPRCertificate.hamiltonianEntry (EPRCertificate.basis i) x *
      EPRCertificate.physical v x) = - (Matrix.toEuclideanLin EPRCertificate.K v) i := by
  have hsum :=
    Fintype.sum_equiv EPRCertificate.basis
      (fun j => EPRCertificate.hamiltonianEntry (EPRCertificate.basis i) (EPRCertificate.basis j) * v j)
      (fun x => EPRCertificate.hamiltonianEntry (EPRCertificate.basis i) x *
        EPRCertificate.physical v x) (by intro j; simp [EPRCertificate.physical])
  have hentry (j : Fin 64) :
      EPRCertificate.hamiltonianEntry (EPRCertificate.basis i) (EPRCertificate.basis j) =
        -EPRCertificate.K i j := by
    unfold EPRCertificate.K
    rw [EPRCertificate.matrix_correspondence]
    ring
  rw [← hsum]
  simp_rw [hentry, neg_mul, Finset.sum_neg_distrib]
  rfl

theorem EPRCertificate.physical_eigenvector_iff (v : EuclideanSpace ℂ (Fin 64)) (energy : ℝ) :
    EPRCertificate.isEigenvector (EPRCertificate.physical v) energy ↔
      v ≠ 0 ∧ Matrix.toEuclideanLin EPRCertificate.K v = (-(energy : ℂ)) • v := by
  have nz : EPRCertificate.physical v ≠ 0 ↔ v ≠ 0 := by
    constructor
    · intro h hv
      apply h
      subst v
      funext x
      rfl
    · intro h hv
      apply h
      apply WithLp.ofLp_injective
      funext i
      simpa [EPRCertificate.physical] using congrFun hv (EPRCertificate.basis i)
  unfold EPRCertificate.isEigenvector
  rw [nz]
  constructor
  · rintro ⟨h, he⟩
    refine ⟨h, ?_⟩
    apply WithLp.ofLp_injective
    funext i
    have hi := he (EPRCertificate.basis i)
    rw [physical_action] at hi
    simp only [EPRCertificate.physical, Equiv.symm_apply_apply] at hi
    change (Matrix.toEuclideanLin EPRCertificate.K v) i = -(energy : ℂ) * v i
    linear_combination -hi
  · rintro ⟨h, he⟩
    refine ⟨h, ?_⟩
    intro x
    obtain ⟨i, rfl⟩ := EPRCertificate.basis.surjective x
    rw [physical_action, he]
    simp [EPRCertificate.physical]

private theorem no_eigenvalue_above (v : EuclideanSpace ℂ (Fin 64)) (energy : ℝ)
    (hnz : v ≠ 0)
    (he : Matrix.toEuclideanLin EPRCertificate.K v = (energy : ℂ) • v) :
    ∃ i : Fin 64, EPRCertificate.K_hermitian.eigenvalues i = energy := by
  let b := EPRCertificate.K_hermitian.eigenvectorBasis
  let T := Matrix.toEuclideanLin EPRCertificate.K
  have heig (i : Fin 64) :
      T (b i) = (EPRCertificate.K_hermitian.eigenvalues i : ℂ) • b i := by
    apply WithLp.ofLp_injective
    exact EPRCertificate.K_hermitian.mulVec_eigenvectorBasis i
  have hc : ∃ i, b.repr v i ≠ 0 := by
    by_contra! hz
    apply hnz
    rw [← b.sum_repr v]
    simp [hz]
  obtain ⟨i,hi⟩ := hc
  refine ⟨i, ?_⟩
  have hcv := congrArg (fun y => b.repr y i) he
  change b.repr (T v) i = b.repr ((energy : ℂ) • v) i at hcv
  rw [EPRCertificate.eigen_coordinates b T _ heig] at hcv
  simp only [map_smul, PiLp.smul_apply, smul_eq_mul] at hcv
  exact Complex.ofReal_injective (mul_right_cancel₀ hi hcv)

theorem EPRCertificate.projected_ground :
    ∃ g : EuclideanSpace ℂ (Fin 64),
      ‖EPRCertificate.approximate - g‖ < (2 / 10^12 : ℝ) ∧
      EPRCertificate.isGroundState (EPRCertificate.physical g) := by
  obtain ⟨top, g, hnz, hdist, heig, hmax⟩ := EPRCertificate.top_projection
  refine ⟨g, hdist, -EPRCertificate.K_hermitian.eigenvalues top, ?_, ?_⟩
  · apply (EPRCertificate.physical_eigenvector_iff _ _).mpr
    refine ⟨hnz, ?_⟩
    simpa only [Complex.ofReal_neg, neg_neg] using heig
  · intro e he
    obtain ⟨φ, hφ⟩ := he
    let v : EuclideanSpace ℂ (Fin 64) := WithLp.toLp 2 (φ ∘ EPRCertificate.basis)
    have hv : EPRCertificate.physical v = φ := by
      funext x
      simp [v, EPRCertificate.physical]
    rw [← hv, EPRCertificate.physical_eigenvector_iff] at hφ
    obtain ⟨i, hi⟩ := no_eigenvalue_above v (-e) hφ.1
      (by simpa only [Complex.ofReal_neg] using hφ.2)
    have h := hmax i
    linarith
