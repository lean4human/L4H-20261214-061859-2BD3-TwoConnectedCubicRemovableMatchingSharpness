import Mathlib

open SimpleGraph

def graphCubic {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v : Fin n, (G.neighborSet v).ncard = 3

def graphKConnected {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  k < n ∧ ∀ S : Finset (Fin n), S.card < k →
    (G.induce ((S : Set (Fin n))ᶜ)).Connected

def graphMatching {n : ℕ} (G : SimpleGraph (Fin n))
    (M : Finset (Sym2 (Fin n))) : Prop :=
  (M : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
    ∀ e ∈ M, ∀ f ∈ M, ∀ v : Fin n, v ∈ e → v ∈ f → e = f

def graphRemovable {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (M : Finset (Sym2 (Fin n))) : Prop :=
  graphMatching G M ∧ graphKConnected (G.deleteEdges (M : Set (Sym2 (Fin n)))) k

def removableMaximum {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (f : Sym2 (Fin n)) (bound : ℕ) : Prop :=
  IsGreatest {m | ∃ M : Finset (Sym2 (Fin n)), graphRemovable G k M ∧ f ∉ M ∧ m = M.card}
    bound

def wishpool_target_prop : Prop :=
  ∀ n ≥ 4, Even n →
    ∃ G : SimpleGraph (Fin n), graphCubic G ∧ graphKConnected G 2 ∧
      (∃ f ∈ G.edgeSet, removableMaximum G 2 f ((n + 4) / 3)) ∧
      (n % 6 = 2 → ∀ f ∈ G.edgeSet, removableMaximum G 2 f ((n + 4) / 3))
