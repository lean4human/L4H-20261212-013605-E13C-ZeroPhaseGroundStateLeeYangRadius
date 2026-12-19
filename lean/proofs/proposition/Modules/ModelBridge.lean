import FiniteCertificate

open scoped BigOperators

def EPRCertificate.graph : SimpleGraph (Fin 6) where
  Adj p q :=
    (p.val,q.val) ∈ EPRCertificate.edges ∨ (q.val,p.val) ∈ EPRCertificate.edges
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := by
    constructor
    intro p
    fin_cases p <;> decide

instance : DecidableRel EPRCertificate.graph.Adj := fun p q =>
  inferInstanceAs (Decidable
    ((p.val,q.val) ∈ EPRCertificate.edges ∨ (q.val,p.val) ∈ EPRCertificate.edges))

theorem EPRCertificate.connected : EPRCertificate.graph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, ?_⟩
  intro i
  have e01 : EPRCertificate.graph.Adj 0 1 := by decide
  have e02 : EPRCertificate.graph.Adj 0 2 := by decide
  have e03 : EPRCertificate.graph.Adj 0 3 := by decide
  have e14 : EPRCertificate.graph.Adj 1 4 := by decide
  have e15 : EPRCertificate.graph.Adj 1 5 := by decide
  fin_cases i
  · exact SimpleGraph.Reachable.rfl
  · exact e01.reachable
  · exact e02.reachable
  · exact e03.reachable
  · exact e01.reachable.trans e14.reachable
  · exact e01.reachable.trans e15.reachable

def EPRCertificate.basis : Fin 64 ≃ (Fin 6 → Fin 2) :=
  (finFunctionFinEquiv (m := 2) (n := 6)).symm

theorem EPRCertificate.basis_bit (x : Fin 64) (p : Fin 6) :
    (EPRCertificate.basis x p).val = EPRCertificate.bit x.val p.val := rfl

noncomputable def EPRCertificate.amplitudeOfEdge (p q : Fin 6) (x : Fin 6 → Fin 2) : ℂ :=
  if x p = 0 ∧ x q = 0 then 1
  else if x p = 1 ∧ x q = 1 then ((1 / 2 : ℝ) : ℂ)
  else 0

theorem EPRCertificate.otherBits (row col : Fin 64) (p q : Fin 6) :
    (EPRCertificate.vertices.all (fun i =>
      (i == p.val) || (i == q.val) ||
        (EPRCertificate.bit row.val i == EPRCertificate.bit col.val i)) = true) ↔
      ∀ k : Fin 6, k ≠ p → k ≠ q →
        EPRCertificate.basis row k = EPRCertificate.basis col k := by
  rw [List.all_eq_true]
  constructor
  · intro check k kp kq
    have hk := check k.val (by simp [EPRCertificate.vertices])
    have hp : k.val ≠ p.val := fun heq => kp (Fin.ext heq)
    have hq : k.val ≠ q.val := fun heq => kq (Fin.ext heq)
    apply Fin.ext
    simpa [hp,hq,EPRCertificate.basis_bit] using hk
  · intro check k hk
    have hlt : k < 6 := by simpa [EPRCertificate.vertices] using hk
    by_cases hp : k = p.val
    · simp [hp]
    by_cases hq : k = q.val
    · simp [hq]
    have h := check ⟨k,hlt⟩ (fun heq => hp (congrArg Fin.val heq))
      (fun heq => hq (congrArg Fin.val heq))
    have heq := congrArg Fin.val h
    simp [hp,hq,EPRCertificate.basis_bit] at heq ⊢
    exact heq

theorem EPRCertificate.edge_correspondence (row col : Fin 64) (p q : Fin 6) :
    (EPRCertificate.edgeEntry row.val col.val (p.val,q.val) : ℂ) =
    if ∀ k : Fin 6, k ≠ p → k ≠ q →
        EPRCertificate.basis row k = EPRCertificate.basis col k then
      4 * EPRCertificate.amplitudeOfEdge p q (EPRCertificate.basis row) *
        EPRCertificate.amplitudeOfEdge p q (EPRCertificate.basis col)
    else 0 := by
  have h := EPRCertificate.otherBits row col p q
  have binary (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases binary (EPRCertificate.basis row p) with hrp | hrp <;>
  rcases binary (EPRCertificate.basis row q) with hrq | hrq <;>
  rcases binary (EPRCertificate.basis col p) with hcp | hcp <;>
  rcases binary (EPRCertificate.basis col q) with hcq | hcq <;>
    by_cases hoff : ∀ k : Fin 6, k ≠ p → k ≠ q →
      EPRCertificate.basis row k = EPRCertificate.basis col k <;>
    norm_num [EPRCertificate.edgeEntry, EPRCertificate.amplitudeOfEdge,
      ← EPRCertificate.basis_bit, Bool.and_eq_true, h, hoff, hrp, hrq, hcp, hcq]

noncomputable def EPRCertificate.hamiltonianEntry (y x : Fin 6 → Fin 2) : ℂ :=
  -(∑ p : Fin 6, ∑ q : Fin 6,
    if p < q ∧ EPRCertificate.graph.Adj p q ∧
      (∀ k : Fin 6, k ≠ p → k ≠ q → y k = x k) then
        EPRCertificate.amplitudeOfEdge p q y * EPRCertificate.amplitudeOfEdge p q x
      else 0)

theorem EPRCertificate.matrix_correspondence (row col : Fin 64) :
    (EPRCertificate.entry row.val col.val : ℂ) =
      -4 * EPRCertificate.hamiltonianEntry (EPRCertificate.basis row) (EPRCertificate.basis col) := by
  classical
  simp [EPRCertificate.entry, EPRCertificate.hamiltonianEntry, EPRCertificate.graph,
      EPRCertificate.edges, Fin.sum_univ_succ, Nat.cast_add]
  have scaled (p q : Fin 6) :
      (EPRCertificate.edgeEntry row.val col.val (p.val,q.val) : ℂ) =
      4 * (if ∀ k : Fin 6, k ≠ p → k ≠ q →
        EPRCertificate.basis row k = EPRCertificate.basis col k then
          EPRCertificate.amplitudeOfEdge p q (EPRCertificate.basis row) *
          EPRCertificate.amplitudeOfEdge p q (EPRCertificate.basis col)
        else 0) := by
    rw [EPRCertificate.edge_correspondence]
    split <;> ring
  have e01 := scaled 0 1
  have e02 := scaled 0 2
  have e03 := scaled 0 3
  have e14 := scaled 1 4
  have e15 := scaled 1 5
  norm_num at e01 e02 e03 e14 e15
  rw [e01, e02, e03, e14, e15]
  simp only [mul_neg, mul_add, mul_ite, mul_zero]
  ring
