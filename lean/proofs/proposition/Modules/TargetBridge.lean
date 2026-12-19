import ModelBridge

open scoped BigOperators

def EPRCertificate.isEigenvector (ψ : (Fin 6 → Fin 2) → ℂ) (energy : ℝ) : Prop :=
  ψ ≠ 0 ∧ ∀ y, (∑ x, EPRCertificate.hamiltonianEntry y x * ψ x) = (energy : ℂ) * ψ y

def EPRCertificate.isGroundState (ψ : (Fin 6 → Fin 2) → ℂ) : Prop :=
  ∃ energy : ℝ, EPRCertificate.isEigenvector ψ energy ∧
    ∀ otherEnergy : ℝ, (∃ φ, EPRCertificate.isEigenvector φ otherEnergy) →
      energy ≤ otherEnergy

noncomputable def EPRCertificate.generating (ψ : (Fin 6 → Fin 2) → ℂ)
    (z : Fin 6 → ℂ) : ℂ :=
  ∑ x, ψ x * ((Finset.univ.filter fun k : Fin 6 => x k = 1).prod z)
