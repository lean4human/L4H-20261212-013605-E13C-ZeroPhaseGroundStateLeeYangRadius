import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (G : SimpleGraph (Fin n)), G.Connected →
    ∀ (s : ℝ), 0 ≤ s → s < 1 →
      let edgeAmplitude : Fin n → Fin n → (Fin n → Fin 2) → ℂ :=
        fun p q x =>
          if x p = 0 ∧ x q = 0 then 1
          else if x p = 1 ∧ x q = 1 then (s : ℂ)
          else 0
      let hamiltonianEntry : (Fin n → Fin 2) → (Fin n → Fin 2) → ℂ :=
        fun y x =>
          -(Finset.univ.sum fun p : Fin n =>
            Finset.univ.sum fun q : Fin n =>
              if p < q ∧ G.Adj p q ∧ (∀ k : Fin n, k ≠ p → k ≠ q → y k = x k) then
                edgeAmplitude p q y * edgeAmplitude p q x
              else 0)
      let isEigenvector : ((Fin n → Fin 2) → ℂ) → ℝ → Prop :=
        fun ψ energy =>
          ψ ≠ 0 ∧ ∀ y : Fin n → Fin 2,
            (Finset.univ.sum fun x => hamiltonianEntry y x * ψ x) = (energy : ℂ) * ψ y
      let inLeeYang : ((Fin n → Fin 2) → ℂ) → ℝ → Prop :=
        fun ψ r =>
          ∀ z : Fin n → ℂ, (∀ k : Fin n, ‖z k‖ < r) →
            (Finset.univ.sum fun x =>
              ψ x * (Finset.univ.filter fun k : Fin n => x k = 1).prod z) ≠ 0
      ∀ ψ : (Fin n → Fin 2) → ℂ,
        (∃ energy : ℝ, isEigenvector ψ energy ∧
          ∀ otherEnergy : ℝ, (∃ φ, isEigenvector φ otherEnergy) → energy ≤ otherEnergy) →
        (∃ r : ℝ, 1 < r ∧ inLeeYang ψ r) ∧
        (0 < s →
          inLeeYang ψ (Real.sqrt s)⁻¹ ∧
          ∀ r : ℝ, (Real.sqrt s)⁻¹ < r → ¬ inLeeYang ψ r)
