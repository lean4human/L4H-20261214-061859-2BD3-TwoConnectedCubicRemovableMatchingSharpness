import Mathlib
import Target

open SimpleGraph

private lemma graphKConnected_mono {n k : ℕ} {G H : SimpleGraph (Fin n)}
    (hle : G ≤ H) (hG : graphKConnected G k) : graphKConnected H k := by
  refine ⟨hG.1, fun S hS => ?_⟩
  have hconn := hG.2 S hS
  have : Nonempty {x : Fin n // x ∈ ((S : Set (Fin n))ᶜ)} := hconn.nonempty
  refine ⟨fun u v => ?_⟩
  obtain ⟨w⟩ := hconn.preconnected u v
  let φ : G.induce ((S : Set (Fin n))ᶜ) →g H.induce ((S : Set (Fin n))ᶜ) :=
    ⟨id, fun hab => hle hab⟩
  exact ⟨w.map φ⟩

private lemma graphKConnected_two_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphKConnected G 2 ↔
      2 < n ∧ G.Connected ∧ ∀ z : Fin n, (G.induce ({z}ᶜ : Set (Fin n))).Connected := by
  constructor
  · intro ⟨hn, h⟩
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    refine ⟨hn, ?_, fun z => ?_⟩
    · have h0 := h ∅ (by simp)
      refine ⟨fun u v => ?_⟩
      obtain ⟨w⟩ := h0.preconnected ⟨u, by simp⟩ ⟨v, by simp⟩
      exact ⟨w.map (SimpleGraph.Embedding.induce _).toHom⟩
    · have hz := h {z} (by simp)
      rwa [Finset.coe_singleton] at hz
  · intro ⟨hn, hG, hz⟩
    refine ⟨hn, fun S hS => ?_⟩
    have hcard : S.card = 0 ∨ S.card = 1 := by omega
    rcases hcard with h0 | h1
    · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
      subst hSe
      have : Nonempty {x : Fin n // x ∈ (((∅ : Finset (Fin n)) : Set (Fin n))ᶜ)} :=
        ⟨⟨⟨0, by omega⟩, by simp⟩⟩
      refine ⟨fun u v => ?_⟩
      obtain ⟨w⟩ := hG.preconnected u.1 v.1
      have hw : ∀ x ∈ w.support, x ∈ (((∅ : Finset (Fin n)) : Set (Fin n))ᶜ) := by simp
      exact ⟨w.induce _ hw⟩
    · obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.coe_singleton]
      exact hz z

private lemma matching_card_le_half_subset {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (Sym2 (Fin n))} (hM : graphMatching G M)
    {A : Finset (Fin n)} (hA : ∀ e ∈ M, ∀ v, v ∈ e → v ∈ A) :
    2 * M.card ≤ A.card := by
  classical
  have hsub : M.biUnion (fun e => Finset.univ.filter (fun v : Fin n => v ∈ e)) ⊆ A := by
    intro v hv
    rw [Finset.mem_biUnion] at hv
    obtain ⟨e, heM, hv'⟩ := hv
    rw [Finset.mem_filter] at hv'
    exact hA e heM v hv'.2
  have hdisj : Set.PairwiseDisjoint (M : Set (Sym2 (Fin n)))
      (fun e => Finset.univ.filter (fun v : Fin n => v ∈ e)) := by
    intro e₁ he₁ e₂ he₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [Finset.mem_filter] at hv₁ hv₂
    exact hne (hM.2 e₁ he₁ e₂ he₂ v hv₁.2 hv₂.2)
  have hcard : ∀ e ∈ M, (Finset.univ.filter (fun v : Fin n => v ∈ e)).card = 2 := by
    intro e he
    have hedge : e ∈ G.edgeSet := hM.1 he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := G.ne_of_adj hedge
      have hset : Finset.univ.filter (fun v : Fin n => v ∈ s(a, b)) = {a, b} := by
        ext v; simp [Sym2.mem_iff]
      rw [hset, Finset.card_pair hab]
  have hsum := Finset.card_biUnion hdisj
  have hle := Finset.card_le_card hsub
  rw [hsum] at hle
  have h2 : ∑ e ∈ M, (Finset.univ.filter (fun v : Fin n => v ∈ e)).card = 2 * M.card := by
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

private lemma matching_card_le_half {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (Sym2 (Fin n))} (hM : graphMatching G M) :
    2 * M.card ≤ n := by
  have h := matching_card_le_half_subset hM (A := Finset.univ) (fun _ _ _ _ => Finset.mem_univ _)
  simpa using h

private lemma not_mem_removable_of_two_edge_cut {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (Sym2 (Fin n))} (hrem : graphRemovable G 2 M)
    (A : Finset (Fin n)) (hA : 2 ≤ A.card) (hAc : 1 ≤ (Finset.univ \ A).card)
    (a₁ a₂ b₁ b₂ : Fin n) (ha₂ : a₂ ∈ A)
    (hcut : ∀ u v : Fin n, G.Adj u v → u ∈ A → v ∉ A →
      s(u, v) = s(a₁, b₁) ∨ s(u, v) = s(a₂, b₂)) :
    s(a₁, b₁) ∉ M := by
  intro hmem
  have h2 := (graphKConnected_two_iff _).1 hrem.2
  have hconn := h2.2.2 a₂
  obtain ⟨x, hxA, hxa₂⟩ : ∃ x ∈ A, x ≠ a₂ := by
    have : 1 ≤ (A.erase a₂).card := by
      have := Finset.card_erase_of_mem ha₂
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (A.erase a₂).card)
    exact ⟨x, Finset.mem_of_mem_erase hx, Finset.ne_of_mem_erase hx⟩
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ A).card)
  have hyA : y ∉ A := (Finset.mem_sdiff.mp hy).2
  have hya₂ : y ≠ a₂ := fun heq => hyA (heq ▸ ha₂)
  obtain ⟨w⟩ := hconn.preconnected ⟨x, hxa₂⟩ ⟨y, hya₂⟩
  have hcross : ∀ {p q : {z : Fin n // z ∈ ({a₂}ᶜ : Set (Fin n))}},
      ((G.deleteEdges (M : Set (Sym2 (Fin n)))).induce ({a₂}ᶜ : Set (Fin n))).Walk p q →
      p.1 ∈ A → q.1 ∉ A →
      ∃ u v : {z : Fin n // z ∈ ({a₂}ᶜ : Set (Fin n))},
        ((G.deleteEdges (M : Set (Sym2 (Fin n)))).induce ({a₂}ᶜ : Set (Fin n))).Adj u v ∧
        u.1 ∈ A ∧ v.1 ∉ A := by
    intro p q w'
    induction w' with
    | nil => intro hp hq; exact absurd hp hq
    | @cons p' q' r' hpq rest ih =>
      intro hp hr
      by_cases hq' : q'.1 ∈ A
      · exact ih hq' hr
      · exact ⟨p', q', hpq, hp, hq'⟩
  obtain ⟨u, v, huv, huA, hvA⟩ := hcross w hxA hyA
  have huv' : G.Adj u.1 v.1 ∧ s(u.1, v.1) ∉ (M : Set (Sym2 (Fin n))) :=
    SimpleGraph.deleteEdges_adj.mp huv
  rcases hcut u.1 v.1 huv'.1 huA hvA with h1 | h2'
  · exact huv'.2 (h1 ▸ hmem)
  · have : a₂ ∈ s(u.1, v.1) := by rw [h2']; simp
    rw [Sym2.mem_iff] at this
    rcases this with h | h
    · exact u.2 h.symm
    · exact v.2 h.symm

-- Finite BFS checker
private def adjListOf {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (skip : Option (Fin n)) (u : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun v => skip ≠ some v && decide (G.Adj u v))

private def bfsReach {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (skip : Option (Fin n)) (start : Fin n) : List (Fin n) :=
  let rec go : ℕ → List (Fin n) → List (Fin n) → List (Fin n)
    | 0, vis, _ => vis
    | _ + 1, vis, [] => vis
    | fuel + 1, vis, u :: q =>
      let nbrs := (adjListOf G skip u).filter (fun v => !(v ∈ vis))
      go fuel (nbrs ++ vis) (q ++ nbrs)
  go n [start] [start]

private lemma bfsReach_reachable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (skip : Option (Fin n)) (start : Fin n) (hskip : skip ≠ some start) :
    ∀ x ∈ bfsReach G skip start,
      ∃ (hx : skip ≠ some x),
        (G.induce {v : Fin n | skip ≠ some v}).Reachable ⟨start, hskip⟩ ⟨x, hx⟩ := by
  have hgo : ∀ fuel vis q,
      (∀ y ∈ vis, ∃ (hy : skip ≠ some y),
        (G.induce {v : Fin n | skip ≠ some v}).Reachable ⟨start, hskip⟩ ⟨y, hy⟩) →
      (∀ y ∈ q, ∃ (hy : skip ≠ some y),
        (G.induce {v : Fin n | skip ≠ some v}).Reachable ⟨start, hskip⟩ ⟨y, hy⟩) →
      ∀ x ∈ bfsReach.go G skip fuel vis q,
        ∃ (hx : skip ≠ some x),
          (G.induce {v : Fin n | skip ≠ some v}).Reachable ⟨start, hskip⟩ ⟨x, hx⟩ := by
    intro fuel
    induction fuel with
    | zero => intro vis q hvis _ x hx; exact hvis x hx
    | succ fuel ih =>
      intro vis q hvis hq
      cases q with
      | nil => exact hvis
      | cons u rest =>
        obtain ⟨hu_skip, hu_reach⟩ := hq u (by simp)
        apply ih
        · intro y hy
          simp only [List.mem_append, List.mem_filter, adjListOf, Bool.and_eq_true,
            decide_eq_true_eq] at hy
          rcases hy with ⟨⟨_, hy_skip, huy⟩, _⟩ | hy_vis
          · refine ⟨hy_skip, hu_reach.trans (SimpleGraph.Adj.reachable huy)⟩
          · exact hvis y hy_vis
        · intro y hy
          simp only [List.mem_append, List.mem_filter, adjListOf, Bool.and_eq_true,
            decide_eq_true_eq] at hy
          rcases hy with hy_rest | ⟨⟨_, hy_skip, huy⟩, _⟩
          · exact hq y (by simp [hy_rest])
          · refine ⟨hy_skip, hu_reach.trans (SimpleGraph.Adj.reachable huy)⟩
  exact hgo n [start] [start]
    (fun y hy => by rw [List.mem_singleton.mp hy]; exact ⟨hskip, Reachable.refl _⟩)
    (fun y hy => by rw [List.mem_singleton.mp hy]; exact ⟨hskip, Reachable.refl _⟩)

private lemma graphKConnected_two_of_bfs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 < n)
    (h0 : ∀ x : Fin n, x ∈ bfsReach G none ⟨0, by omega⟩)
    (hz : ∀ z : Fin n,
      let st : Fin n := if z.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      ∀ x : Fin n, x ≠ z → x ∈ bfsReach G (some z) st) :
    graphKConnected G 2 := by
  rw [graphKConnected_two_iff]
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨hn, ?_, fun z => ?_⟩
  · refine ⟨fun u v => ?_⟩
    have hu := bfsReach_reachable G none ⟨0, by omega⟩ (by simp) u (h0 u)
    have hv := bfsReach_reachable G none ⟨0, by omega⟩ (by simp) v (h0 v)
    obtain ⟨_, hru⟩ := hu
    obtain ⟨_, hrv⟩ := hv
    obtain ⟨w⟩ := hru.symm.trans hrv
    exact ⟨w.map (SimpleGraph.Embedding.induce _).toHom⟩
  · let st : Fin n := if z.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hst_ne : st ≠ z := by
      dsimp only [st]
      split_ifs with h
      · intro heq; have hval : (1 : ℕ) = z.val := congrArg Fin.val heq; omega
      · intro heq; have hval : (0 : ℕ) = z.val := congrArg Fin.val heq; omega
    have hst : some z ≠ some st := fun heq => hst_ne (Option.some.inj heq).symm
    have : Nonempty {x : Fin n // x ∈ ({z}ᶜ : Set (Fin n))} := ⟨⟨st, hst_ne⟩⟩
    refine ⟨fun u v => ?_⟩
    have hu := bfsReach_reachable G (some z) st hst u.1 (hz z u.1 u.2)
    have hv := bfsReach_reachable G (some z) st hst v.1 (hz z v.1 v.2)
    obtain ⟨_, hru⟩ := hu
    obtain ⟨_, hrv⟩ := hv
    obtain ⟨w⟩ := hru.symm.trans hrv
    have hset : ({v : Fin n | some z ≠ some v} : Set (Fin n)) = ({z}ᶜ : Set (Fin n)) := by
      ext x; simp [ne_comm]
    let φ : G.induce {v : Fin n | some z ≠ some v} →g G.induce ({z}ᶜ : Set (Fin n)) :=
      ⟨fun p => ⟨p.1, hset ▸ p.2⟩, fun hab => hab⟩
    exact ⟨w.map φ⟩

private def graphFromEdges {n : ℕ} (edges : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance {n : ℕ} (edges : List (Fin n × Fin n)) :
    DecidableRel (graphFromEdges edges).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)))

private def finsetOfPairs {n : ℕ} (L : List (Fin n × Fin n)) : Finset (Sym2 (Fin n)) :=
  (L.map fun p => s(p.1, p.2)).toFinset

private lemma graphCubic_of_dec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : ∀ v : Fin n, (Finset.univ.filter (fun w => G.Adj v w)).card = 3) :
    graphCubic G := by
  intro v
  have hset : G.neighborSet v = (Finset.univ.filter (fun w => G.Adj v w) : Set (Fin n)) := by
    ext w; simp [SimpleGraph.neighborSet]
  rw [hset, Set.ncard_coe_finset, h v]

-- Petersen graph on Fin 10
private def petersenEdges : List (Fin 10 × Fin 10) :=
  [(0,1),(1,2),(2,3),(3,4),(4,0),
   (0,5),(1,6),(2,7),(3,8),(4,9),
   (5,7),(7,9),(9,6),(6,8),(8,5)]

private def petersenGraph : SimpleGraph (Fin 10) := graphFromEdges petersenEdges

private instance : DecidableRel petersenGraph.Adj :=
  inferInstanceAs (DecidableRel (graphFromEdges petersenEdges).Adj)

private lemma petersen_cubic : graphCubic petersenGraph :=
  graphCubic_of_dec _ (by decide)

private def petersenNbrs (v : Fin 10) : List (Fin 10) :=
  (List.finRange 10).filter (fun w => decide (petersenGraph.Adj v w))

private def delMatchAdj (chosen : List (Fin 10 × Fin 10)) (u v : Fin 10) : Bool :=
  decide (petersenGraph.Adj u v) &&
    !(chosen.any fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u))

private def delMatchReach0 (chosen : List (Fin 10 × Fin 10)) : List (Fin 10) :=
  let rec go : ℕ → List (Fin 10) → List (Fin 10) → List (Fin 10)
    | 0, vis, _ => vis
    | _ + 1, vis, [] => vis
    | fuel + 1, vis, u :: q =>
      let nbrs := (List.finRange 10).filter (fun v => delMatchAdj chosen u v && !(v ∈ vis))
      go fuel (nbrs ++ vis) (q ++ nbrs)
  go 10 [0] [0]

private def isClosedProper (chosen : List (Fin 10 × Fin 10)) : Bool :=
  let R := delMatchReach0 chosen
  (0 ∈ R) &&
  !(List.finRange 10).all (fun v => v ∈ R) &&
  R.all (fun u => (List.finRange 10).all fun v => !(delMatchAdj chosen u v) || (v ∈ R))

private def checkAllPMs : ℕ → List (Fin 10) → List (Fin 10 × Fin 10) → Bool
  | 0, [], chosen => isClosedProper chosen
  | 0, _ :: _, _ => false
  | _ + 1, [], chosen => isClosedProper chosen
  | fuel + 1, v :: rest, chosen =>
    if chosen.any (fun p => p.1 == v || p.2 == v) then
      checkAllPMs fuel rest chosen
    else
      (petersenNbrs v).all fun w =>
        if chosen.any (fun p => p.1 == w || p.2 == w) then true
        else checkAllPMs fuel rest ((v, w) :: chosen)

private lemma checkAllPMs_true : checkAllPMs 10 (List.finRange 10) [] = true := by decide

private lemma petersen_pm_closed_set (M : Finset (Sym2 (Fin 10)))
    (hM : graphMatching petersenGraph M) (hcard : M.card = 5) :
    ∃ R : Finset (Fin 10), (0 : Fin 10) ∈ R ∧ (∃ w : Fin 10, w ∉ R) ∧
      ∀ u ∈ R, ∀ v : Fin 10, petersenGraph.Adj u v → s(u, v) ∉ M → v ∈ R := by
  classical
  have hcov : ∀ v : Fin 10, ∃ w : Fin 10, s(v, w) ∈ M := by
    have hbi : (M.biUnion fun e => Finset.univ.filter (fun v : Fin 10 => v ∈ e)).card = 10 := by
      have hdisj : Set.PairwiseDisjoint (M : Set (Sym2 (Fin 10)))
          (fun e => Finset.univ.filter (fun v : Fin 10 => v ∈ e)) := by
        intro e₁ he₁ e₂ he₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        rw [Finset.mem_filter] at hv₁ hv₂
        exact hne (hM.2 e₁ he₁ e₂ he₂ v hv₁.2 hv₂.2)
      rw [Finset.card_biUnion hdisj]
      have hc : ∀ e ∈ M, (Finset.univ.filter (fun v : Fin 10 => v ∈ e)).card = 2 := by
        intro e he
        have hedge : e ∈ petersenGraph.edgeSet := hM.1 he
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := petersenGraph.ne_of_adj hedge
          have hset : Finset.univ.filter (fun v : Fin 10 => v ∈ s(a, b)) = {a, b} := by
            ext v; simp [Sym2.mem_iff]
          rw [hset, Finset.card_pair hab]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, hcard]
    have heq : (M.biUnion fun e => Finset.univ.filter (fun v : Fin 10 => v ∈ e)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hbi)
    intro v
    have hv : v ∈ M.biUnion fun e => Finset.univ.filter (fun x : Fin 10 => x ∈ e) := by
      rw [heq]; exact Finset.mem_univ v
    rw [Finset.mem_biUnion] at hv
    obtain ⟨e, heM, hv'⟩ := hv
    rw [Finset.mem_filter] at hv'
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.mem_iff] at hv'
      rcases hv'.2 with rfl | rfl
      · exact ⟨b, heM⟩
      · exact ⟨a, by rwa [Sym2.eq_swap]⟩
  have hwalk : ∀ fuel rest chosen,
      rest.length ≤ fuel →
      checkAllPMs fuel rest chosen = true →
      (∀ p ∈ chosen, s(p.1, p.2) ∈ M) →
      (∀ v : Fin 10, v ∈ rest ∨ chosen.any (fun p => p.1 == v || p.2 == v) = true) →
      ∃ chosenFull, isClosedProper chosenFull = true ∧
        (∀ p ∈ chosenFull, s(p.1, p.2) ∈ M) := by
    intro fuel
    induction fuel with
    | zero =>
      intro rest chosen hlen hchk hsub _
      cases rest with
      | nil => exact ⟨chosen, hchk, hsub⟩
      | cons _ _ => simp at hlen
    | succ fuel ih =>
      intro rest chosen hlen hchk hsub hall
      cases rest with
      | nil => exact ⟨chosen, hchk, hsub⟩
      | cons v tail =>
        simp only [checkAllPMs] at hchk
        split_ifs at hchk with hv
        · apply ih tail chosen (by simp at hlen; omega) hchk hsub
          intro x
          rcases hall x with hx | hx
          · simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact Or.inr hv
            · exact Or.inl hx
          · exact Or.inr hx
        · obtain ⟨w, hvwM⟩ := hcov v
          have hvw_adj : petersenGraph.Adj v w := hM.1 hvwM
          have hw_nbr : w ∈ petersenNbrs v := by
            simp [petersenNbrs, List.mem_finRange, hvw_adj]
          rw [List.all_eq_true] at hchk
          have hw_chk := hchk w hw_nbr
          have hw_unmatched : chosen.any (fun p => p.1 == w || p.2 == w) = false := by
            cases h : chosen.any (fun p => p.1 == w || p.2 == w) with
            | false => rfl
            | true =>
              rw [List.any_eq_true] at h
              obtain ⟨p, hp, hp'⟩ := h
              simp only [Bool.or_eq_true, beq_iff_eq] at hp'
              have hpM := hsub p hp
              have heq : s(v, w) = s(p.1, p.2) := by
                rcases hp' with rfl | rfl
                · exact hM.2 s(v, p.1) hvwM s(p.1, p.2) hpM p.1 (by simp) (by simp)
                · exact hM.2 s(v, p.2) hvwM s(p.1, p.2) hpM p.2 (by simp) (by simp)
              have hv_in : v ∈ s(p.1, p.2) := by rw [← heq]; simp
              rw [Sym2.mem_iff] at hv_in
              have : chosen.any (fun p => p.1 == v || p.2 == v) = true := by
                rw [List.any_eq_true]
                exact ⟨p, hp, by rcases hv_in with rfl | rfl <;> simp⟩
              exact absurd this hv
          simp only [hw_unmatched, Bool.false_eq_true, ↓reduceIte] at hw_chk
          apply ih tail ((v, w) :: chosen) (by simp at hlen; omega) hw_chk
          · intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact hvwM
            · exact hsub p hp
          · intro x
            rcases hall x with hx | hx
            · simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · right; simp
              · left; exact hx
            · right; simp [hx]
  obtain ⟨chosenFull, hclosed, hsub⟩ :=
    hwalk 10 (List.finRange 10) [] (by decide) checkAllPMs_true (by simp)
      (fun v => Or.inl (List.mem_finRange v))
  simp only [isClosedProper, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq] at hclosed
  obtain ⟨⟨h0R, hnotall⟩, hRclosed⟩ := hclosed
  have hnotall' : ∃ w : Fin 10, w ∉ delMatchReach0 chosenFull := by
    by_contra hall
    push Not at hall
    have : (List.finRange 10).all (fun v => decide (v ∈ delMatchReach0 chosenFull)) = true := by
      rw [List.all_eq_true]
      intro v _; exact decide_eq_true (hall v)
    exact absurd this (by rw [hnotall]; decide)
  obtain ⟨w, hwR⟩ := hnotall'
  refine ⟨(delMatchReach0 chosenFull).toFinset, List.mem_toFinset.mpr h0R,
    ⟨w, fun hw => hwR (List.mem_toFinset.mp hw)⟩, ?_⟩
  intro u hu v huv huvM
  have huL : u ∈ delMatchReach0 chosenFull := List.mem_toFinset.mp hu
  have huv_del : delMatchAdj chosenFull u v = true := by
    simp only [delMatchAdj, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.any_eq_false, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, not_or, not_and]
    refine ⟨huv, fun p hp => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩⟩
    · subst h1; subst h2; exact huvM (hsub p hp)
    · subst h1; subst h2; exact huvM (by rw [Sym2.eq_swap]; exact hsub p hp)
  have hstep := hRclosed u huL v (List.mem_finRange v)
  simp only [huv_del, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hstep
  exact List.mem_toFinset.mpr hstep

private lemma petersen_pm_not_connected (M : Finset (Sym2 (Fin 10)))
    (hM : graphMatching petersenGraph M) (hcard : M.card = 5) :
    ¬ (petersenGraph.deleteEdges (M : Set (Sym2 (Fin 10)))).Connected := by
  obtain ⟨R, h0R, ⟨w, hwR⟩, hRclosed⟩ := petersen_pm_closed_set M hM hcard
  intro hconn
  obtain ⟨walk⟩ := hconn.preconnected 0 w
  have hstay : ∀ {a b : Fin 10},
      (petersenGraph.deleteEdges (M : Set (Sym2 (Fin 10)))).Walk a b →
      a ∈ R → b ∈ R := by
    intro a b w'
    induction w' with
    | nil => exact id
    | @cons u v c huv rest ih =>
      intro huR
      have huv' := SimpleGraph.deleteEdges_adj.mp huv
      exact ih (hRclosed u huR v huv'.1 huv'.2)
  exact hwR (hstay walk h0R)

private lemma petersen_gadget_matching_le_four {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (Sym2 (Fin n))} (hrem : graphRemovable G 2 M)
    (ι : Fin 10 ↪ Fin n)
    (hadj : ∀ u v : Fin 10, G.Adj (ι u) (ι v) ↔ petersenGraph.Adj u v ∧ s(u, v) ≠ s(0, 1))
    (hcross : ∀ u : Fin 10, ∀ y : Fin n, y ∉ Set.range ι → G.Adj (ι u) y → u = 0 ∨ u = 1) :
    (M.filter fun e => ∀ x, x ∈ e → x ∈ Set.range ι).card ≤ 4 := by
  classical
  let M_in := M.filter fun e => ∀ x, x ∈ e → x ∈ Set.range ι
  let M_pet : Finset (Sym2 (Fin 10)) :=
    Finset.univ.filter fun e => Sym2.map ι e ∈ M_in
  have hcard_eq : M_pet.card = M_in.card := by
    refine Finset.card_bij (fun e _ => Sym2.map ι e) ?_ ?_ ?_
    · intro e he; exact (Finset.mem_filter.mp he).2
    · intro e₁ _ e₂ _ heq; exact Sym2.map.injective ι.injective heq
    · intro e he
      have he' := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨u, rfl⟩ := he' a (by simp)
        obtain ⟨v, rfl⟩ := he' b (by simp)
        exact ⟨s(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using he⟩, by simp⟩
  have hMpet : graphMatching petersenGraph M_pet := by
    refine ⟨?_, ?_⟩
    · intro e he
      have heIn : Sym2.map ι e ∈ M_in := (Finset.mem_filter.mp he).2
      have heM : Sym2.map ι e ∈ M := (Finset.mem_filter.mp heIn).1
      have heG : Sym2.map ι e ∈ G.edgeSet := hrem.1.1 heM
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Sym2.map_mk, mem_edgeSet] at heG ⊢
        exact ((hadj u v).mp heG).1
    · intro e₁ he₁ e₂ he₂ v hv₁ hv₂
      have he₁M : Sym2.map ι e₁ ∈ M := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).2).1
      have he₂M : Sym2.map ι e₂ ∈ M := (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).2).1
      have heq := hrem.1.2 (Sym2.map ι e₁) he₁M (Sym2.map ι e₂) he₂M (ι v)
        (Sym2.mem_map.mpr ⟨v, hv₁, rfl⟩) (Sym2.mem_map.mpr ⟨v, hv₂, rfl⟩)
      exact Sym2.map.injective ι.injective heq
  have hle5 : 2 * M_pet.card ≤ 10 := matching_card_le_half hMpet
  change M_in.card ≤ 4
  by_contra hgt
  have h5 : M_pet.card = 5 := by omega
  have h01_not : s((0 : Fin 10), (1 : Fin 10)) ∉ M_pet := by
    intro hmem
    have heM : s(ι 0, ι 1) ∈ M := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).2).1
    have heG : G.Adj (ι 0) (ι 1) := hrem.1.1 heM
    exact ((hadj 0 1).mp heG).2 rfl
  obtain ⟨R, h0R, ⟨w, hwR⟩, hRclosed⟩ := petersen_pm_closed_set M_pet hMpet h5
  have h1R : (1 : Fin 10) ∈ R := hRclosed 0 h0R 1 (by decide) h01_not
  have hconn := ((graphKConnected_two_iff _).1 hrem.2).2.1
  obtain ⟨walk⟩ := hconn.preconnected (ι 0) (ι w)
  have hstay : ∀ {a b : Fin n},
      (G.deleteEdges (M : Set (Sym2 (Fin n)))).Walk a b →
      (∀ u : Fin 10, a = ι u → u ∈ R) →
      (∀ u : Fin 10, b = ι u → u ∈ R) := by
    intro a b w'
    induction w' with
    | nil => exact id
    | @cons p q c hpq rest ih =>
      intro hp
      apply ih
      intro u hu
      subst hu
      by_cases hp_in : p ∈ Set.range ι
      · obtain ⟨v, rfl⟩ := hp_in
        have hvR : v ∈ R := hp v rfl
        have hpq' := SimpleGraph.deleteEdges_adj.mp hpq
        have hvu : petersenGraph.Adj v u := ((hadj v u).mp hpq'.1).1
        have hvuM : s(v, u) ∉ M_pet := by
          intro hmem
          have heM : s(ι v, ι u) ∈ M := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).2).1
          exact hpq'.2 heM
        exact hRclosed v hvR u hvu hvuM
      · have hpq' := SimpleGraph.deleteEdges_adj.mp hpq
        have hu01 := hcross u p hp_in hpq'.1.symm
        rcases hu01 with rfl | rfl
        · exact h0R
        · exact h1R
  exact hwR (hstay walk (fun u hu => (ι.injective hu.symm) ▸ h0R) w rfl)

-- Base case n = 4: K4
private def k4Edges : List (Fin 4 × Fin 4) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
private def k4Graph : SimpleGraph (Fin 4) := graphFromEdges k4Edges
private instance : DecidableRel k4Graph.Adj :=
  inferInstanceAs (DecidableRel (graphFromEdges k4Edges).Adj)

private lemma base_n4 :
    ∃ G : SimpleGraph (Fin 4), graphCubic G ∧ graphKConnected G 2 ∧
      (∃ f ∈ G.edgeSet, removableMaximum G 2 f ((4 + 4) / 3)) ∧
      (4 % 6 = 2 → ∀ f ∈ G.edgeSet, removableMaximum G 2 f ((4 + 4) / 3)) := by
  let M : Finset (Sym2 (Fin 4)) := finsetOfPairs [(0,2),(1,3)]
  have hM : graphMatching k4Graph M := ⟨fun e => by revert e; decide, by decide⟩
  have hdel : graphKConnected (k4Graph.deleteEdges (M : Set (Sym2 (Fin 4)))) 2 :=
    graphKConnected_two_of_bfs _ (by omega) (by decide) (by decide)
  refine ⟨k4Graph, graphCubic_of_dec _ (by decide),
    graphKConnected_mono (SimpleGraph.deleteEdges_le _) hdel, ?_, by omega⟩
  refine ⟨s(0, 1), by decide, ⟨M, ⟨hM, hdel⟩, by decide, by decide⟩, ?_⟩
  rintro m ⟨M', hrem', _, rfl⟩
  have := matching_card_le_half hrem'.1
  omega

-- Base case n = 6: K3,3
private def k33Edges : List (Fin 6 × Fin 6) :=
  [(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5)]
private def k33Graph : SimpleGraph (Fin 6) := graphFromEdges k33Edges
private instance : DecidableRel k33Graph.Adj :=
  inferInstanceAs (DecidableRel (graphFromEdges k33Edges).Adj)

private lemma base_n6 :
    ∃ G : SimpleGraph (Fin 6), graphCubic G ∧ graphKConnected G 2 ∧
      (∃ f ∈ G.edgeSet, removableMaximum G 2 f ((6 + 4) / 3)) ∧
      (6 % 6 = 2 → ∀ f ∈ G.edgeSet, removableMaximum G 2 f ((6 + 4) / 3)) := by
  let M : Finset (Sym2 (Fin 6)) := finsetOfPairs [(0,4),(1,5),(2,3)]
  have hM : graphMatching k33Graph M := ⟨fun e => by revert e; decide, by decide⟩
  have hdel : graphKConnected (k33Graph.deleteEdges (M : Set (Sym2 (Fin 6)))) 2 :=
    graphKConnected_two_of_bfs _ (by omega) (by decide) (by decide)
  refine ⟨k33Graph, graphCubic_of_dec _ (by decide),
    graphKConnected_mono (SimpleGraph.deleteEdges_le _) hdel, ?_, by omega⟩
  refine ⟨s(0, 3), by decide, ⟨M, ⟨hM, hdel⟩, by decide, by decide⟩, ?_⟩
  rintro m ⟨M', hrem', _, rfl⟩
  have := matching_card_le_half hrem'.1
  omega

-- Base case n = 8: Q3 (cube), 8 % 6 = 2
private def q3Edges : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(0,4),(1,3),(1,5),(2,3),(2,6),(3,7),(4,5),(4,6),(5,7),(6,7)]
private def q3Graph : SimpleGraph (Fin 8) := graphFromEdges q3Edges
private instance : DecidableRel q3Graph.Adj :=
  inferInstanceAs (DecidableRel (graphFromEdges q3Edges).Adj)

private lemma base_n8 :
    ∃ G : SimpleGraph (Fin 8), graphCubic G ∧ graphKConnected G 2 ∧
      (∃ f ∈ G.edgeSet, removableMaximum G 2 f ((8 + 4) / 3)) ∧
      (8 % 6 = 2 → ∀ f ∈ G.edgeSet, removableMaximum G 2 f ((8 + 4) / 3)) := by
  let M1 : Finset (Sym2 (Fin 8)) := finsetOfPairs [(0,2),(1,5),(3,7),(4,6)]
  let M2 : Finset (Sym2 (Fin 8)) := finsetOfPairs [(0,4),(1,3),(2,6),(5,7)]
  have hM1 : graphMatching q3Graph M1 := ⟨fun e => by revert e; decide, by decide⟩
  have hM2 : graphMatching q3Graph M2 := ⟨fun e => by revert e; decide, by decide⟩
  have hdel1 : graphKConnected (q3Graph.deleteEdges (M1 : Set (Sym2 (Fin 8)))) 2 :=
    graphKConnected_two_of_bfs _ (by omega) (by decide) (by decide)
  have hdel2 : graphKConnected (q3Graph.deleteEdges (M2 : Set (Sym2 (Fin 8)))) 2 :=
    graphKConnected_two_of_bfs _ (by omega) (by decide) (by decide)
  have hdisj : Disjoint M1 M2 := by decide
  have hall : ∀ f ∈ q3Graph.edgeSet, removableMaximum q3Graph 2 f ((8 + 4) / 3) := by
    intro f _
    refine ⟨?_, ?_⟩
    · by_cases hf1 : f ∈ M1
      · have hf2 : f ∉ M2 := Finset.disjoint_left.mp hdisj hf1
        exact ⟨M2, ⟨hM2, hdel2⟩, hf2, by decide⟩
      · exact ⟨M1, ⟨hM1, hdel1⟩, hf1, by decide⟩
    · rintro m ⟨M', hrem', _, rfl⟩
      have := matching_card_le_half hrem'.1
      omega
  refine ⟨q3Graph, graphCubic_of_dec _ (by decide),
    graphKConnected_mono (SimpleGraph.deleteEdges_le _) hdel1,
    ⟨s(0, 1), by decide, hall s(0, 1) (by decide)⟩, fun _ => hall⟩

-- Base case n = 10: Petersen graph
private lemma base_n10 :
    ∃ G : SimpleGraph (Fin 10), graphCubic G ∧ graphKConnected G 2 ∧
      (∃ f ∈ G.edgeSet, removableMaximum G 2 f ((10 + 4) / 3)) ∧
      (10 % 6 = 2 → ∀ f ∈ G.edgeSet, removableMaximum G 2 f ((10 + 4) / 3)) := by
  let M : Finset (Sym2 (Fin 10)) := finsetOfPairs [(0,4),(1,2),(3,8),(7,9)]
  have hM : graphMatching petersenGraph M := ⟨fun e => by revert e; decide, by decide⟩
  have hdel : graphKConnected (petersenGraph.deleteEdges (M : Set (Sym2 (Fin 10)))) 2 :=
    graphKConnected_two_of_bfs _ (by omega) (by decide) (by decide)
  refine ⟨petersenGraph, petersen_cubic,
    graphKConnected_mono (SimpleGraph.deleteEdges_le _) hdel, ?_, by omega⟩
  refine ⟨s(0, 1), by decide, ⟨M, ⟨hM, hdel⟩, by decide, by decide⟩, ?_⟩
  rintro m ⟨M', hrem', _, rfl⟩
  have hle : 2 * M'.card ≤ 10 := matching_card_le_half hrem'.1
  by_contra hgt
  have h5 : M'.card = 5 := by omega
  exact petersen_pm_not_connected M' hrem'.1 h5 ((graphKConnected_two_iff _).1 hrem'.2).2.1

-- Base case n = 12: Petersen with vertex 0 replaced by triangle (0, 10, 11)
private def p12Edges : List (Fin 12 × Fin 12) :=
  [(1,2),(2,3),(3,4),(1,6),(2,7),(3,8),(4,9),
   (5,7),(7,9),(9,6),(6,8),(8,5),
   (0,10),(10,11),(11,0),(0,1),(10,4),(11,5)]
private def p12Graph : SimpleGraph (Fin 12) := graphFromEdges p12Edges
private instance : DecidableRel p12Graph.Adj :=
  inferInstanceAs (DecidableRel (graphFromEdges p12Edges).Adj)

private def p12Nbrs (v : Fin 12) : List (Fin 12) :=
  (List.finRange 12).filter (fun w => decide (p12Graph.Adj v w))

private def delMatch12Adj (chosen : List (Fin 12 × Fin 12)) (u v : Fin 12) : Bool :=
  decide (p12Graph.Adj u v) &&
    !(chosen.any fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u))

private def delMatch12Reach0 (chosen : List (Fin 12 × Fin 12)) : List (Fin 12) :=
  let rec go : ℕ → List (Fin 12) → List (Fin 12) → List (Fin 12)
    | 0, vis, _ => vis
    | _ + 1, vis, [] => vis
    | fuel + 1, vis, u :: q =>
      let nbrs := (List.finRange 12).filter (fun v => delMatch12Adj chosen u v && !(v ∈ vis))
      go fuel (nbrs ++ vis) (q ++ nbrs)
  go 12 [0] [0]

private def isClosedProper12 (chosen : List (Fin 12 × Fin 12)) : Bool :=
  let R := delMatch12Reach0 chosen
  (0 ∈ R) &&
  !(List.finRange 12).all (fun v => v ∈ R) &&
  R.all (fun u => (List.finRange 12).all fun v => !(delMatch12Adj chosen u v) || (v ∈ R))

private def checkAllPMs12 : ℕ → List (Fin 12) → List (Fin 12 × Fin 12) → Bool
  | 0, [], chosen => isClosedProper12 chosen
  | 0, _ :: _, _ => false
  | _ + 1, [], chosen => isClosedProper12 chosen
  | fuel + 1, v :: rest, chosen =>
    if chosen.any (fun p => p.1 == v || p.2 == v) then
      checkAllPMs12 fuel rest chosen
    else
      (p12Nbrs v).all fun w =>
        if chosen.any (fun p => p.1 == w || p.2 == w) then true
        else checkAllPMs12 fuel rest ((v, w) :: chosen)

private lemma checkAllPMs12_true : checkAllPMs12 12 (List.finRange 12) [] = true := by decide

private lemma p12_pm_not_connected (M : Finset (Sym2 (Fin 12)))
    (hM : graphMatching p12Graph M) (hcard : M.card = 6) :
    ¬ (p12Graph.deleteEdges (M : Set (Sym2 (Fin 12)))).Connected := by
  classical
  have hcov : ∀ v : Fin 12, ∃ w : Fin 12, s(v, w) ∈ M := by
    have hbi : (M.biUnion fun e => Finset.univ.filter (fun v : Fin 12 => v ∈ e)).card = 12 := by
      have hdisj : Set.PairwiseDisjoint (M : Set (Sym2 (Fin 12)))
          (fun e => Finset.univ.filter (fun v : Fin 12 => v ∈ e)) := by
        intro e₁ he₁ e₂ he₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        rw [Finset.mem_filter] at hv₁ hv₂
        exact hne (hM.2 e₁ he₁ e₂ he₂ v hv₁.2 hv₂.2)
      rw [Finset.card_biUnion hdisj]
      have hc : ∀ e ∈ M, (Finset.univ.filter (fun v : Fin 12 => v ∈ e)).card = 2 := by
        intro e he
        have hedge : e ∈ p12Graph.edgeSet := hM.1 he
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := p12Graph.ne_of_adj hedge
          have hset : Finset.univ.filter (fun v : Fin 12 => v ∈ s(a, b)) = {a, b} := by
            ext v; simp [Sym2.mem_iff]
          rw [hset, Finset.card_pair hab]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, hcard]
    have heq : (M.biUnion fun e => Finset.univ.filter (fun v : Fin 12 => v ∈ e)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hbi)
    intro v
    have hv : v ∈ M.biUnion fun e => Finset.univ.filter (fun x : Fin 12 => x ∈ e) := by
      rw [heq]; exact Finset.mem_univ v
    rw [Finset.mem_biUnion] at hv
    obtain ⟨e, heM, hv'⟩ := hv
    rw [Finset.mem_filter] at hv'
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.mem_iff] at hv'
      rcases hv'.2 with rfl | rfl
      · exact ⟨b, heM⟩
      · exact ⟨a, by rwa [Sym2.eq_swap]⟩
  have hwalk : ∀ fuel rest chosen,
      rest.length ≤ fuel →
      checkAllPMs12 fuel rest chosen = true →
      (∀ p ∈ chosen, s(p.1, p.2) ∈ M) →
      (∀ v : Fin 12, v ∈ rest ∨ chosen.any (fun p => p.1 == v || p.2 == v) = true) →
      ∃ chosenFull, isClosedProper12 chosenFull = true ∧
        (∀ p ∈ chosenFull, s(p.1, p.2) ∈ M) := by
    intro fuel
    induction fuel with
    | zero =>
      intro rest chosen hlen hchk hsub _
      cases rest with
      | nil => exact ⟨chosen, hchk, hsub⟩
      | cons _ _ => simp at hlen
    | succ fuel ih =>
      intro rest chosen hlen hchk hsub hall
      cases rest with
      | nil => exact ⟨chosen, hchk, hsub⟩
      | cons v tail =>
        simp only [checkAllPMs12] at hchk
        split_ifs at hchk with hv
        · apply ih tail chosen (by simp at hlen; omega) hchk hsub
          intro x
          rcases hall x with hx | hx
          · simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact Or.inr hv
            · exact Or.inl hx
          · exact Or.inr hx
        · obtain ⟨w, hvwM⟩ := hcov v
          have hvw_adj : p12Graph.Adj v w := hM.1 hvwM
          have hw_nbr : w ∈ p12Nbrs v := by
            simp [p12Nbrs, List.mem_finRange, hvw_adj]
          rw [List.all_eq_true] at hchk
          have hw_chk := hchk w hw_nbr
          have hw_unmatched : chosen.any (fun p => p.1 == w || p.2 == w) = false := by
            cases h : chosen.any (fun p => p.1 == w || p.2 == w) with
            | false => rfl
            | true =>
              rw [List.any_eq_true] at h
              obtain ⟨p, hp, hp'⟩ := h
              simp only [Bool.or_eq_true, beq_iff_eq] at hp'
              have hpM := hsub p hp
              have heq : s(v, w) = s(p.1, p.2) := by
                rcases hp' with rfl | rfl
                · exact hM.2 s(v, p.1) hvwM s(p.1, p.2) hpM p.1 (by simp) (by simp)
                · exact hM.2 s(v, p.2) hvwM s(p.1, p.2) hpM p.2 (by simp) (by simp)
              have hv_in : v ∈ s(p.1, p.2) := by rw [← heq]; simp
              rw [Sym2.mem_iff] at hv_in
              have : chosen.any (fun p => p.1 == v || p.2 == v) = true := by
                rw [List.any_eq_true]
                exact ⟨p, hp, by rcases hv_in with rfl | rfl <;> simp⟩
              exact absurd this hv
          simp only [hw_unmatched, Bool.false_eq_true, ↓reduceIte] at hw_chk
          apply ih tail ((v, w) :: chosen) (by simp at hlen; omega) hw_chk
          · intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact hvwM
            · exact hsub p hp
          · intro x
            rcases hall x with hx | hx
            · simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · right; simp
              · left; exact hx
            · right; simp [hx]
  obtain ⟨chosenFull, hclosed, hsub⟩ :=
    hwalk 12 (List.finRange 12) [] (by decide) checkAllPMs12_true (by simp)
      (fun v => Or.inl (List.mem_finRange v))
  simp only [isClosedProper12, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq] at hclosed
  obtain ⟨⟨h0R, hnotall⟩, hRclosed⟩ := hclosed
  have hnotall' : ∃ w : Fin 12, w ∉ delMatch12Reach0 chosenFull := by
    by_contra hall
    push Not at hall
    have : (List.finRange 12).all (fun v => decide (v ∈ delMatch12Reach0 chosenFull)) = true := by
      rw [List.all_eq_true]
      intro v _; exact decide_eq_true (hall v)
    exact absurd this (by rw [hnotall]; decide)
  obtain ⟨w, hwR⟩ := hnotall'
  intro hconn
  obtain ⟨walk⟩ := hconn.preconnected 0 w
  have hstay : ∀ {a b : Fin 12},
      (p12Graph.deleteEdges (M : Set (Sym2 (Fin 12)))).Walk a b →
      a ∈ delMatch12Reach0 chosenFull → b ∈ delMatch12Reach0 chosenFull := by
    intro a b w'
    induction w' with
    | nil => exact id
    | @cons u v c huv rest ih =>
      intro huR
      apply ih
      have huv' := SimpleGraph.deleteEdges_adj.mp huv
      have huv_del : delMatch12Adj chosenFull u v = true := by
        simp only [delMatch12Adj, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          List.any_eq_false, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, not_or, not_and]
        refine ⟨huv'.1, fun p hp => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩⟩
        · subst h1; subst h2; exact huv'.2 (hsub p hp)
        · subst h1; subst h2; exact huv'.2 (by rw [Sym2.eq_swap]; exact hsub p hp)
      have hstep := hRclosed u huR v (List.mem_finRange v)
      simp only [huv_del, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hstep
      exact hstep
  exact hwR (hstay walk h0R)

-- Remaining edges of p12Graph after removing M = [(0,10),(1,2),(3,4),(5,7),(6,8)]
private def p12RemEdges : List (Fin 12 × Fin 12) :=
  [(2,3),(1,6),(2,7),(3,8),(4,9),
   (7,9),(9,6),(8,5),
   (10,11),(11,0),(0,1),(10,4),(11,5)]
private def p12RemGraph : SimpleGraph (Fin 12) := graphFromEdges p12RemEdges
private instance : DecidableRel p12RemGraph.Adj :=
  inferInstanceAs (DecidableRel (graphFromEdges p12RemEdges).Adj)

private lemma base_n12 :
    ∃ G : SimpleGraph (Fin 12), graphCubic G ∧ graphKConnected G 2 ∧
      (∃ f ∈ G.edgeSet, removableMaximum G 2 f ((12 + 4) / 3)) ∧
      (12 % 6 = 2 → ∀ f ∈ G.edgeSet, removableMaximum G 2 f ((12 + 4) / 3)) := by
  let M : Finset (Sym2 (Fin 12)) := finsetOfPairs [(0,10),(1,2),(3,4),(5,7),(6,8)]
  have hM : graphMatching p12Graph M := by
    have hmem : ∀ e, e ∈ M ↔ e = s(0,10) ∨ e = s(1,2) ∨ e = s(3,4) ∨ e = s(5,7) ∨ e = s(6,8) := by
      intro e; simp [M, finsetOfPairs]
    refine ⟨?_, ?_⟩
    · intro e he
      rcases (hmem e).mp he with rfl | rfl | rfl | rfl | rfl <;> decide
    · intro e he f hf v hve hvf
      rcases (hmem e).mp he with rfl | rfl | rfl | rfl | rfl <;>
      rcases (hmem f).mp hf with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; revert v hve hvf; decide)
  have hle : p12RemGraph ≤ p12Graph.deleteEdges (M : Set (Sym2 (Fin 12))) := by
    intro u v huv
    rw [SimpleGraph.deleteEdges_adj]
    revert u v huv; decide
  have hrem2 : graphKConnected p12RemGraph 2 :=
    graphKConnected_two_of_bfs p12RemGraph (by omega) (by decide) (by decide)
  have hdel : graphKConnected (p12Graph.deleteEdges (M : Set (Sym2 (Fin 12)))) 2 :=
    graphKConnected_mono hle hrem2
  refine ⟨p12Graph, graphCubic_of_dec _ (by decide),
    graphKConnected_mono (SimpleGraph.deleteEdges_le _) hdel, ?_, by omega⟩
  refine ⟨s(0, 1), by decide, ⟨M, ⟨hM, hdel⟩, by decide, by decide⟩, ?_⟩
  rintro m ⟨M', hrem', _, rfl⟩
  have hle6 : 2 * M'.card ≤ 12 := matching_card_le_half hrem'.1
  by_contra hgt
  have h6 : M'.card = 6 := by omega
  exact p12_pm_not_connected M' hrem'.1 h6 ((graphKConnected_two_iff _).1 hrem'.2).2.1

-- Gadget definitions for n >= 14 ladder
private def k4GadEdges : List (Fin 4 × Fin 4) := [(0,2),(0,3),(1,2),(1,3),(2,3)]
private def k4Gad : SimpleGraph (Fin 4) := graphFromEdges k4GadEdges
private instance : DecidableRel k4Gad.Adj :=
  inferInstanceAs (DecidableRel (graphFromEdges k4GadEdges).Adj)

private def petGadEdges : List (Fin 10 × Fin 10) :=
  [(1,2),(2,3),(3,4),(4,0),
   (0,5),(1,6),(2,7),(3,8),(4,9),
   (5,7),(7,9),(9,6),(6,8),(8,5)]
private def petGad : SimpleGraph (Fin 10) := graphFromEdges petGadEdges
private instance : DecidableRel petGad.Adj :=
  inferInstanceAs (DecidableRel (graphFromEdges petGadEdges).Adj)

private def mKList (c : Bool) : List (Fin 4 × Fin 4) :=
  if c then [(0,2),(1,3)] else [(0,3),(1,2)]
private def mK (c : Bool) : Finset (Sym2 (Fin 4)) := finsetOfPairs (mKList c)

private def mPList (c : Bool) : List (Fin 10 × Fin 10) :=
  if c then [(0,4),(1,2),(3,8),(7,9)] else [(0,5),(1,6),(2,3),(4,9)]
private def mP (c : Bool) : Finset (Sym2 (Fin 10)) := finsetOfPairs (mPList c)

private lemma mK_disjoint : Disjoint (mK false) (mK true) := by decide
private lemma mP_disjoint : Disjoint (mP false) (mP true) := by decide
private lemma mK_card (c : Bool) : (mK c).card = 2 := by cases c <;> decide
private lemma mP_card (c : Bool) : (mP c).card = 4 := by cases c <;> decide
private lemma mK_matching (c : Bool) : graphMatching k4Gad (mK c) := by
  cases c <;> exact ⟨fun e => by revert e; decide, by decide⟩
private lemma mP_matching (c : Bool) : graphMatching petGad (mP c) := by
  cases c <;> exact ⟨fun e => by revert e; decide, by decide⟩

private lemma k4Gad_deg_inner (u : Fin 4) (h0 : u ≠ 0) (h1 : u ≠ 1) :
    (Finset.univ.filter fun b : Fin 4 => k4Gad.Adj u b).card = 3 := by revert u h0 h1; decide
private lemma petGad_deg_inner (u : Fin 10) (h0 : u ≠ 0) (h1 : u ≠ 1) :
    (Finset.univ.filter fun b : Fin 10 => petGad.Adj u b).card = 3 := by revert u h0 h1; decide
private lemma k4Gad_adj0 (b : Fin 4) : k4Gad.Adj 0 b ↔ b = 2 ∨ b = 3 := by revert b; decide
private lemma k4Gad_adj1 (b : Fin 4) : k4Gad.Adj 1 b ↔ b = 2 ∨ b = 3 := by revert b; decide
private lemma petGad_adj0 (b : Fin 10) : petGad.Adj 0 b ↔ b = 4 ∨ b = 5 := by revert b; decide
private lemma petGad_adj1 (b : Fin 10) : petGad.Adj 1 b ↔ b = 2 ∨ b = 6 := by revert b; decide
private lemma petGad_iff_petersen (u v : Fin 10) :
    petGad.Adj u v ↔ petersenGraph.Adj u v ∧ s(u, v) ≠ s(0, 1) := by revert u v; decide

private def k4GadRem (c : Bool) : SimpleGraph (Fin 4) :=
  graphFromEdges (if c then [(0,3),(1,2),(2,3)] else [(0,2),(1,3),(2,3)])
private instance (c : Bool) : DecidableRel (k4GadRem c).Adj := by
  cases c <;> exact inferInstanceAs (DecidableRel (graphFromEdges _).Adj)

private def petGadRem (c : Bool) : SimpleGraph (Fin 10) :=
  graphFromEdges (if c then
    [(2,3),(3,4),(0,5),(1,6),(2,7),(4,9),(5,7),(9,6),(6,8),(8,5)]
  else
    [(1,2),(3,4),(4,0),(2,7),(3,8),(5,7),(7,9),(9,6),(6,8),(8,5)])
private instance (c : Bool) : DecidableRel (petGadRem c).Adj := by
  cases c <;> exact inferInstanceAs (DecidableRel (graphFromEdges _).Adj)

private lemma k4GadRem_le (c : Bool) :
    k4GadRem c ≤ k4Gad.deleteEdges (mK c : Set (Sym2 (Fin 4))) := by
  cases c <;> intro u v huv <;> rw [SimpleGraph.deleteEdges_adj] <;> revert u v huv <;> decide

private lemma petGadRem_le (c : Bool) :
    petGadRem c ≤ petGad.deleteEdges (mP c : Set (Sym2 (Fin 10))) := by
  cases c <;> intro u v huv <;> rw [SimpleGraph.deleteEdges_adj] <;> revert u v huv <;> decide

private lemma k4GadRem_conn (c : Bool) : (k4GadRem c).Connected := by
  have h0 : ∀ x : Fin 4, x ∈ bfsReach (k4GadRem c) none 0 := by cases c <;> decide
  refine ⟨fun u v => ?_⟩
  obtain ⟨_, hu⟩ := bfsReach_reachable (k4GadRem c) none 0 (by simp) u (h0 u)
  obtain ⟨_, hv⟩ := bfsReach_reachable (k4GadRem c) none 0 (by simp) v (h0 v)
  obtain ⟨w⟩ := hu.symm.trans hv
  exact ⟨w.map (SimpleGraph.Embedding.induce _).toHom⟩

private lemma petGadRem_conn (c : Bool) : (petGadRem c).Connected := by
  have h0 : ∀ x : Fin 10, x ∈ bfsReach (petGadRem c) none 0 := by cases c <;> decide
  refine ⟨fun u v => ?_⟩
  obtain ⟨_, hu⟩ := bfsReach_reachable (petGadRem c) none 0 (by simp) u (h0 u)
  obtain ⟨_, hv⟩ := bfsReach_reachable (petGadRem c) none 0 (by simp) v (h0 v)
  obtain ⟨w⟩ := hu.symm.trans hv
  exact ⟨w.map (SimpleGraph.Embedding.induce _).toHom⟩

private lemma k4GadRem_reach_terminal (c : Bool) (z u : Fin 4) (huz : u ≠ z) :
    (∃ (h0 : (0 : Fin 4) ≠ z),
      ((k4GadRem c).induce ({z}ᶜ : Set (Fin 4))).Reachable ⟨u, huz⟩ ⟨0, h0⟩) ∨
    (∃ (h1 : (1 : Fin 4) ≠ z),
      ((k4GadRem c).induce ({z}ᶜ : Set (Fin 4))).Reachable ⟨u, huz⟩ ⟨1, h1⟩) := by
  have hchk : ∀ (z u : Fin 4), u ≠ z →
      (z ≠ 0 ∧ u ∈ bfsReach (k4GadRem c) (some z) 0) ∨
      (z ≠ 1 ∧ u ∈ bfsReach (k4GadRem c) (some z) 1) := by
    cases c <;> decide
  rcases hchk z u huz with ⟨hz0, hmem⟩ | ⟨hz1, hmem⟩
  · left
    refine ⟨hz0.symm, ?_⟩
    have hs : some z ≠ some (0 : Fin 4) := fun h => hz0 (Option.some.inj h)
    obtain ⟨_, hr⟩ := bfsReach_reachable (k4GadRem c) (some z) 0 hs u hmem
    obtain ⟨w⟩ := hr.symm
    have hset : ({v : Fin 4 | some z ≠ some v} : Set (Fin 4)) = ({z}ᶜ : Set (Fin 4)) := by
      ext x; simp [ne_comm]
    let φ : (k4GadRem c).induce {v : Fin 4 | some z ≠ some v} →g
        (k4GadRem c).induce ({z}ᶜ : Set (Fin 4)) := ⟨fun p => ⟨p.1, hset ▸ p.2⟩, fun h => h⟩
    exact ⟨w.map φ⟩
  · right
    refine ⟨hz1.symm, ?_⟩
    have hs : some z ≠ some (1 : Fin 4) := fun h => hz1 (Option.some.inj h)
    obtain ⟨_, hr⟩ := bfsReach_reachable (k4GadRem c) (some z) 1 hs u hmem
    obtain ⟨w⟩ := hr.symm
    have hset : ({v : Fin 4 | some z ≠ some v} : Set (Fin 4)) = ({z}ᶜ : Set (Fin 4)) := by
      ext x; simp [ne_comm]
    let φ : (k4GadRem c).induce {v : Fin 4 | some z ≠ some v} →g
        (k4GadRem c).induce ({z}ᶜ : Set (Fin 4)) := ⟨fun p => ⟨p.1, hset ▸ p.2⟩, fun h => h⟩
    exact ⟨w.map φ⟩

private lemma petGadRem_reach_terminal (c : Bool) (z u : Fin 10) (huz : u ≠ z) :
    (∃ (h0 : (0 : Fin 10) ≠ z),
      ((petGadRem c).induce ({z}ᶜ : Set (Fin 10))).Reachable ⟨u, huz⟩ ⟨0, h0⟩) ∨
    (∃ (h1 : (1 : Fin 10) ≠ z),
      ((petGadRem c).induce ({z}ᶜ : Set (Fin 10))).Reachable ⟨u, huz⟩ ⟨1, h1⟩) := by
  have hchk : ∀ (z u : Fin 10), u ≠ z →
      (z ≠ 0 ∧ u ∈ bfsReach (petGadRem c) (some z) 0) ∨
      (z ≠ 1 ∧ u ∈ bfsReach (petGadRem c) (some z) 1) := by
    cases c <;> decide
  rcases hchk z u huz with ⟨hz0, hmem⟩ | ⟨hz1, hmem⟩
  · left
    refine ⟨hz0.symm, ?_⟩
    have hs : some z ≠ some (0 : Fin 10) := fun h => hz0 (Option.some.inj h)
    obtain ⟨_, hr⟩ := bfsReach_reachable (petGadRem c) (some z) 0 hs u hmem
    obtain ⟨w⟩ := hr.symm
    have hset : ({v : Fin 10 | some z ≠ some v} : Set (Fin 10)) = ({z}ᶜ : Set (Fin 10)) := by
      ext x; simp [ne_comm]
    let φ : (petGadRem c).induce {v : Fin 10 | some z ≠ some v} →g
        (petGadRem c).induce ({z}ᶜ : Set (Fin 10)) := ⟨fun p => ⟨p.1, hset ▸ p.2⟩, fun h => h⟩
    exact ⟨w.map φ⟩
  · right
    refine ⟨hz1.symm, ?_⟩
    have hs : some z ≠ some (1 : Fin 10) := fun h => hz1 (Option.some.inj h)
    obtain ⟨_, hr⟩ := bfsReach_reachable (petGadRem c) (some z) 1 hs u hmem
    obtain ⟨w⟩ := hr.symm
    have hset : ({v : Fin 10 | some z ≠ some v} : Set (Fin 10)) = ({z}ᶜ : Set (Fin 10)) := by
      ext x; simp [ne_comm]
    let φ : (petGadRem c).induce {v : Fin 10 | some z ≠ some v} →g
        (petGadRem c).induce ({z}ᶜ : Set (Fin 10)) := ⟨fun p => ⟨p.1, hset ▸ p.2⟩, fun h => h⟩
    exact ⟨w.map φ⟩

-- Inductive vertex type for the n >= 14 ladder
private inductive LadderV (hasK4 : Bool) (r : ℕ) (d : Fin 3) where
  | left : Fin (if hasK4 then 4 else 10) → LadderV hasK4 r d
  | midRail : Fin r → Bool → LadderV hasK4 r d
  | midPet : Fin r → Fin 10 → LadderV hasK4 r d
  | rung : Fin d.val → Bool → LadderV hasK4 r d
  | right : Fin 10 → LadderV hasK4 r d
  deriving DecidableEq

private def ladderEquivSum (hasK4 : Bool) (r : ℕ) (d : Fin 3) :
    LadderV hasK4 r d ≃
      Fin (if hasK4 then 4 else 10) ⊕ (Fin r × Bool) ⊕ (Fin r × Fin 10) ⊕ (Fin d.val × Bool) ⊕ Fin 10 where
  toFun
    | .left u => Sum.inl u
    | .midRail k b => Sum.inr (Sum.inl (k, b))
    | .midPet k u => Sum.inr (Sum.inr (Sum.inl (k, u)))
    | .rung j b => Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, b))))
    | .right u => Sum.inr (Sum.inr (Sum.inr (Sum.inr u)))
  invFun
    | Sum.inl u => .left u
    | Sum.inr (Sum.inl (k, b)) => .midRail k b
    | Sum.inr (Sum.inr (Sum.inl (k, u))) => .midPet k u
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, b)))) => .rung j b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr u))) => .right u
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with u | (⟨k, b⟩ | ⟨k, u⟩ | ⟨j, b⟩ | u) <;> rfl

private instance (hasK4 : Bool) (r : ℕ) (d : Fin 3) : Fintype (LadderV hasK4 r d) :=
  Fintype.ofEquiv _ (ladderEquivSum hasK4 r d).symm

private lemma ladderV_card (hasK4 : Bool) (r : ℕ) (d : Fin 3) :
    Fintype.card (LadderV hasK4 r d) = (if hasK4 then 4 else 10) + 12 * r + 2 * d.val + 10 := by
  rw [Fintype.card_congr (ladderEquivSum hasK4 r d)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  cases hasK4 <;> ring

private def leftTerm (hasK4 : Bool) (b : Bool) : Fin (if hasK4 then 4 else 10) :=
  match hasK4 with
  | true => if b then 1 else 0
  | false => if b then 1 else 0

private def railV {hasK4 : Bool} {r : ℕ} {d : Fin 3} (t : ℕ) (_ht : t ≤ r + d.val + 1) (b : Bool) :
    LadderV hasK4 r d :=
  if h0 : t = 0 then
    .left (leftTerm hasK4 b)
  else if hr : t ≤ r then
    .midRail ⟨t - 1, by omega⟩ b
  else if hd : t ≤ r + d.val then
    .rung ⟨t - 1 - r, by omega⟩ b
  else
    .right (if b then 1 else 0)

private lemma railV_inj {hasK4 : Bool} {r : ℕ} {d : Fin 3}
    {t₁ t₂ : ℕ} {ht₁ : t₁ ≤ r + d.val + 1} {ht₂ : t₂ ≤ r + d.val + 1} {b₁ b₂ : Bool}
    (h : railV (hasK4 := hasK4) (r := r) (d := d) t₁ ht₁ b₁ = railV t₂ ht₂ b₂) :
    t₁ = t₂ ∧ b₁ = b₂ := by
  have hst : ∀ (t : ℕ) (ht : t ≤ r + d.val + 1) (b : Bool),
      (match railV (hasK4 := hasK4) (r := r) (d := d) t ht b with
       | .left _ => 0 | .midRail k _ => 1 + k.val | .midPet k _ => 1 + k.val
       | .rung j _ => 1 + r + j.val | .right _ => 1 + r + d.val) = t := by
    intro t ht b; unfold railV; split_ifs <;> simp <;> omega
  have ht : t₁ = t₂ := by
    have h1 := hst t₁ ht₁ b₁; have h2 := hst t₂ ht₂ b₂; rw [h] at h1; omega
  subst ht
  refine ⟨rfl, ?_⟩
  by_contra hne
  have h1 : b₁ = !b₂ := by cases b₁ <;> cases b₂ <;> first | rfl | exact absurd rfl hne
  subst h1
  unfold railV at h
  by_cases c0 : t₁ = 0
  · simp only [c0, ↓reduceDIte] at h
    cases hasK4 <;> cases b₂ <;> simp [leftTerm] at h
  · by_cases cr : t₁ ≤ r
    · simp only [c0, cr, ↓reduceDIte] at h
      rcases LadderV.midRail.inj h with ⟨_, hb⟩
      cases b₂ <;> simp at hb
    · by_cases cd : t₁ ≤ r + d.val
      · simp only [c0, cr, cd, ↓reduceDIte] at h
        rcases LadderV.rung.inj h with ⟨_, hb⟩
        cases b₂ <;> simp at hb
      · simp only [c0, cr, cd, ↓reduceDIte] at h
        cases b₂ <;> simp at h

private def leftGadAdj (hasK4 : Bool) :
    Fin (if hasK4 then 4 else 10) → Fin (if hasK4 then 4 else 10) → Prop :=
  match hasK4 with
  | true => k4Gad.Adj
  | false => petGad.Adj

private def isRailEdge {hasK4 : Bool} {r : ℕ} {d : Fin 3} (u v : LadderV hasK4 r d) : Prop :=
  ∃ (t : ℕ) (ht : t + 1 ≤ r + d.val + 1) (b : Bool),
    (u = railV t (by omega) b ∧ v = railV (t + 1) ht b) ∨
    (v = railV t (by omega) b ∧ u = railV (t + 1) ht b)

private def isAttachEdge {hasK4 : Bool} {r : ℕ} {d : Fin 3} (u v : LadderV hasK4 r d) : Prop :=
  ∃ (k : Fin r) (b : Bool),
    (u = .midRail k b ∧ v = .midPet k (if b then 1 else 0)) ∨
    (v = .midRail k b ∧ u = .midPet k (if b then 1 else 0))

private def isRungEdge {hasK4 : Bool} {r : ℕ} {d : Fin 3} (u v : LadderV hasK4 r d) : Prop :=
  ∃ j : Fin d.val,
    (u = .rung j false ∧ v = .rung j true) ∨ (u = .rung j true ∧ v = .rung j false)

private def isInnerEdge {hasK4 : Bool} {r : ℕ} {d : Fin 3} (u v : LadderV hasK4 r d) : Prop :=
  (∃ a b, u = .left a ∧ v = .left b ∧ leftGadAdj hasK4 a b) ∨
  (∃ k a b, u = .midPet k a ∧ v = .midPet k b ∧ petGad.Adj a b) ∨
  (∃ a b, u = .right a ∧ v = .right b ∧ petGad.Adj a b)

private def ladderGraph (hasK4 : Bool) (r : ℕ) (d : Fin 3) : SimpleGraph (LadderV hasK4 r d) where
  Adj u v := isInnerEdge u v ∨ isRailEdge u v ∨ isAttachEdge u v ∨ isRungEdge u v
  symm := ⟨fun u v h => by
    rcases h with (⟨a, b, rfl, rfl, hab⟩ | ⟨k, a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩) |
        ⟨t, ht, b, h1 | h2⟩ | ⟨k, b, h1 | h2⟩ | ⟨j, h1 | h2⟩
    · left; left; refine ⟨b, a, rfl, rfl, ?_⟩; cases hasK4 <;> exact hab.symm
    · left; right; left; exact ⟨k, b, a, rfl, rfl, hab.symm⟩
    · left; right; right; exact ⟨b, a, rfl, rfl, hab.symm⟩
    · right; left; exact ⟨t, ht, b, Or.inr h1⟩
    · right; left; exact ⟨t, ht, b, Or.inl h2⟩
    · right; right; left; exact ⟨k, b, Or.inr h1⟩
    · right; right; left; exact ⟨k, b, Or.inl h2⟩
    · right; right; right; exact ⟨j, Or.inr ⟨h1.2, h1.1⟩⟩
    · right; right; right; exact ⟨j, Or.inl ⟨h2.2, h2.1⟩⟩⟩
  loopless := ⟨fun u h => by
    rcases h with (⟨a, b, h1, h2, hab⟩ | ⟨k, a, b, h1, h2, hab⟩ | ⟨a, b, h1, h2, hab⟩) |
        ⟨t, ht, b, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨k, b, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · cases h1.symm.trans h2
      cases hasK4
      · exact petGad.loopless.irrefl _ hab
      · exact k4Gad.loopless.irrefl _ hab
    · cases h1.symm.trans h2; exact petGad.loopless.irrefl _ hab
    · cases h1.symm.trans h2; exact petGad.loopless.irrefl _ hab
    · have := (railV_inj (h1.symm.trans h2)).1; omega
    · have := (railV_inj (h1.symm.trans h2)).1; omega
    · cases h1.symm.trans h2
    · cases h1.symm.trans h2
    · cases h1.symm.trans h2
    · cases h1.symm.trans h2⟩

private def stageOf {hasK4 : Bool} {r : ℕ} {d : Fin 3} : LadderV hasK4 r d → ℕ
  | .left _ => 0
  | .midRail k _ => 1 + k.val
  | .midPet k _ => 1 + k.val
  | .rung j _ => 1 + r + j.val
  | .right _ => 1 + r + d.val

private lemma stageOf_railV {hasK4 : Bool} {r : ℕ} {d : Fin 3}
    (t : ℕ) (ht : t ≤ r + d.val + 1) (b : Bool) :
    stageOf (railV (hasK4 := hasK4) (r := r) (d := d) t ht b) = t := by
  unfold railV
  split_ifs <;> simp only [stageOf] <;> omega

private lemma graphCubic_congr {n : ℕ} {V : Type} [Fintype V] (e : V ≃ Fin n)
    (G : SimpleGraph V) (hG : ∀ v : V, (G.neighborSet v).ncard = 3) :
    graphCubic (G.map e.toEmbedding) := by
  intro x
  have hset : (G.map e.toEmbedding).neighborSet x = e '' (G.neighborSet (e.symm x)) := by
    ext y
    simp only [SimpleGraph.neighborSet, Set.mem_ofPred_eq, SimpleGraph.map_adj,
      Equiv.toEmbedding_apply, Set.mem_image]
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      refine ⟨b, ?_, hb⟩
      have : a = e.symm x := e.injective (by simp [ha])
      rwa [← this]
    · rintro ⟨b, hb, rfl⟩
      exact ⟨e.symm x, b, hb, by simp, rfl⟩
  rw [hset, Set.ncard_image_of_injective _ e.injective, hG]

private lemma ladderGraph_deg3 (hasK4 : Bool) (r : ℕ) (d : Fin 3) (v : LadderV hasK4 r d) :
    ((ladderGraph hasK4 r d).neighborSet v).ncard = 3 := by
  have hcard_eq : ∀ (S : Finset (LadderV hasK4 r d)),
      (∀ w, (ladderGraph hasK4 r d).Adj v w ↔ w ∈ S) → S.card = 3 →
      ((ladderGraph hasK4 r d).neighborSet v).ncard = 3 := by
    intro S hS hcard
    have hset : (ladderGraph hasK4 r d).neighborSet v = (S : Set (LadderV hasK4 r d)) := by
      ext w; exact hS w
    rw [hset, Set.ncard_coe_finset, hcard]
  have hrail_adj : ∀ {t : ℕ} (ht : t ≤ r + d.val + 1) (b : Bool) (w : LadderV hasK4 r d),
      isRailEdge (railV (hasK4 := hasK4) (r := r) (d := d) t ht b) w ↔
        (∃ (ht' : 0 < t), w = railV (t - 1) (by omega) b) ∨
        (∃ (ht' : t + 1 ≤ r + d.val + 1), w = railV (t + 1) ht' b) := by
    intro t ht b w
    constructor
    · rintro ⟨t', ht', b', ⟨h1, rfl⟩ | ⟨rfl, h2⟩⟩
      · obtain ⟨rfl, rfl⟩ := railV_inj h1
        exact Or.inr ⟨ht', rfl⟩
      · obtain ⟨hteq, rfl⟩ := railV_inj h2
        left
        refine ⟨by omega, ?_⟩
        congr 1; omega
    · rintro (⟨ht', rfl⟩ | ⟨ht', rfl⟩)
      · refine ⟨t - 1, by omega, b, Or.inr ⟨rfl, ?_⟩⟩
        congr 1; omega
      · exact ⟨t, ht', b, Or.inl ⟨rfl, rfl⟩⟩
  cases v with
  | left u =>
    cases hasK4 with
    | true =>
      by_cases hu0 : u = 0
      · subst hu0
        let w1 : LadderV true r d := railV 1 (by omega) false
        apply hcard_eq {.left 2, .left 3, w1}
        · intro w
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hadj
            rcases hadj with (⟨a, b, h1, rfl, hab⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨_, _, h1, _, _⟩) |
                hrail | ⟨_, _, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
            · cases h1
              rcases (k4Gad_adj0 b).mp hab with rfl | rfl <;> simp
            · cases h1
            · cases h1
            · have h0eq : (LadderV.left (0 : Fin 4) : LadderV true r d) = railV 0 (by omega) false := by
                simp [railV, leftTerm]
              rw [h0eq, hrail_adj] at hrail
              rcases hrail with ⟨h, _⟩ | ⟨_, rfl⟩
              · omega
              · right; right; rfl
            · cases h1
            · cases h1
            · cases h1
            · cases h1
          · rintro (rfl | rfl | rfl)
            · left; left; exact ⟨0, 2, rfl, rfl, (k4Gad_adj0 2).mpr (Or.inl rfl)⟩
            · left; left; exact ⟨0, 3, rfl, rfl, (k4Gad_adj0 3).mpr (Or.inr rfl)⟩
            · right; left; exact ⟨0, by omega, false, Or.inl ⟨by simp [railV, leftTerm], rfl⟩⟩
        · have hne1 : (LadderV.left (2 : Fin 4) : LadderV true r d) ≠ .left 3 := by intro h; cases h
          have hne2 : (LadderV.left (2 : Fin 4) : LadderV true r d) ≠ w1 := by
            intro heq; have := congrArg stageOf heq; rw [stageOf_railV] at this; simp [stageOf] at this
          have hne3 : (LadderV.left (3 : Fin 4) : LadderV true r d) ≠ w1 := by
            intro heq; have := congrArg stageOf heq; rw [stageOf_railV] at this; simp [stageOf] at this
          rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
              Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
      · by_cases hu1 : u = 1
        · subst hu1
          let w1 : LadderV true r d := railV 1 (by omega) true
          apply hcard_eq {.left 2, .left 3, w1}
          · intro w
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hadj
              rcases hadj with (⟨a, b, h1, rfl, hab⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨_, _, h1, _, _⟩) |
                  hrail | ⟨_, _, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
              · cases h1
                rcases (k4Gad_adj1 b).mp hab with rfl | rfl <;> simp
              · cases h1
              · cases h1
              · have h1eq : (LadderV.left (1 : Fin 4) : LadderV true r d) = railV 0 (by omega) true := by
                  simp [railV, leftTerm]
                rw [h1eq, hrail_adj] at hrail
                rcases hrail with ⟨h, _⟩ | ⟨_, rfl⟩
                · omega
                · right; right; rfl
              · cases h1
              · cases h1
              · cases h1
              · cases h1
            · rintro (rfl | rfl | rfl)
              · left; left; exact ⟨1, 2, rfl, rfl, (k4Gad_adj1 2).mpr (Or.inl rfl)⟩
              · left; left; exact ⟨1, 3, rfl, rfl, (k4Gad_adj1 3).mpr (Or.inr rfl)⟩
              · right; left; exact ⟨0, by omega, true, Or.inl ⟨by simp [railV, leftTerm], rfl⟩⟩
          · have hne1 : (LadderV.left (2 : Fin 4) : LadderV true r d) ≠ .left 3 := by intro h; cases h
            have hne2 : (LadderV.left (2 : Fin 4) : LadderV true r d) ≠ w1 := by
              intro heq; have := congrArg stageOf heq; rw [stageOf_railV] at this; simp [stageOf] at this
            have hne3 : (LadderV.left (3 : Fin 4) : LadderV true r d) ≠ w1 := by
              intro heq; have := congrArg stageOf heq; rw [stageOf_railV] at this; simp [stageOf] at this
            rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
                Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
        · let S : Finset (LadderV true r d) :=
            (Finset.univ.filter fun b : Fin 4 => k4Gad.Adj u b).image LadderV.left
          apply hcard_eq S
          · intro w
            simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hadj
              rcases hadj with (⟨a, b, h1, rfl, hab⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨_, _, h1, _, _⟩) |
                  ⟨t, ht, b, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
              · cases h1; exact ⟨b, hab, rfl⟩
              · cases h1
              · cases h1
              · have hst := congrArg stageOf h1; rw [stageOf_railV] at hst; simp [stageOf] at hst
                subst hst; simp [railV, leftTerm] at h1; cases b <;> simp at h1 <;> contradiction
              · have hst := congrArg stageOf h1; rw [stageOf_railV] at hst; simp [stageOf] at hst
              · cases h1
              · cases h1
              · cases h1
              · cases h1
            · rintro ⟨b, hab, rfl⟩
              left; left; exact ⟨u, b, rfl, rfl, hab⟩
          · rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
            exact k4Gad_deg_inner u hu0 hu1
    | false =>
      by_cases hu0 : u = 0
      · subst hu0
        let w1 : LadderV false r d := railV 1 (by omega) false
        apply hcard_eq {.left 4, .left 5, w1}
        · intro w
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hadj
            rcases hadj with (⟨a, b, h1, rfl, hab⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨_, _, h1, _, _⟩) |
                hrail | ⟨_, _, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
            · cases h1
              rcases (petGad_adj0 b).mp hab with rfl | rfl <;> simp
            · cases h1
            · cases h1
            · have h0eq : (LadderV.left (0 : Fin 10) : LadderV false r d) = railV 0 (by omega) false := by
                simp [railV, leftTerm]
              rw [h0eq, hrail_adj] at hrail
              rcases hrail with ⟨h, _⟩ | ⟨_, rfl⟩
              · omega
              · right; right; rfl
            · cases h1
            · cases h1
            · cases h1
            · cases h1
          · rintro (rfl | rfl | rfl)
            · left; left; exact ⟨0, 4, rfl, rfl, (petGad_adj0 4).mpr (Or.inl rfl)⟩
            · left; left; exact ⟨0, 5, rfl, rfl, (petGad_adj0 5).mpr (Or.inr rfl)⟩
            · right; left; exact ⟨0, by omega, false, Or.inl ⟨by simp [railV, leftTerm], rfl⟩⟩
        · have hne1 : (LadderV.left (4 : Fin 10) : LadderV false r d) ≠ .left 5 := by intro h; cases h
          have hne2 : (LadderV.left (4 : Fin 10) : LadderV false r d) ≠ w1 := by
            intro heq; have := congrArg stageOf heq; rw [stageOf_railV] at this; simp [stageOf] at this
          have hne3 : (LadderV.left (5 : Fin 10) : LadderV false r d) ≠ w1 := by
            intro heq; have := congrArg stageOf heq; rw [stageOf_railV] at this; simp [stageOf] at this
          rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
              Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
      · by_cases hu1 : u = 1
        · subst hu1
          let w1 : LadderV false r d := railV 1 (by omega) true
          apply hcard_eq {.left 2, .left 6, w1}
          · intro w
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hadj
              rcases hadj with (⟨a, b, h1, rfl, hab⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨_, _, h1, _, _⟩) |
                  hrail | ⟨_, _, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
              · cases h1
                rcases (petGad_adj1 b).mp hab with rfl | rfl <;> simp
              · cases h1
              · cases h1
              · have h1eq : (LadderV.left (1 : Fin 10) : LadderV false r d) = railV 0 (by omega) true := by
                  simp [railV, leftTerm]
                rw [h1eq, hrail_adj] at hrail
                rcases hrail with ⟨h, _⟩ | ⟨_, rfl⟩
                · omega
                · right; right; rfl
              · cases h1
              · cases h1
              · cases h1
              · cases h1
            · rintro (rfl | rfl | rfl)
              · left; left; exact ⟨1, 2, rfl, rfl, (petGad_adj1 2).mpr (Or.inl rfl)⟩
              · left; left; exact ⟨1, 6, rfl, rfl, (petGad_adj1 6).mpr (Or.inr rfl)⟩
              · right; left; exact ⟨0, by omega, true, Or.inl ⟨by simp [railV, leftTerm], rfl⟩⟩
          · have hne1 : (LadderV.left (2 : Fin 10) : LadderV false r d) ≠ .left 6 := by intro h; cases h
            have hne2 : (LadderV.left (2 : Fin 10) : LadderV false r d) ≠ w1 := by
              intro heq; have := congrArg stageOf heq; rw [stageOf_railV] at this; simp [stageOf] at this
            have hne3 : (LadderV.left (6 : Fin 10) : LadderV false r d) ≠ w1 := by
              intro heq; have := congrArg stageOf heq; rw [stageOf_railV] at this; simp [stageOf] at this
            rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
                Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
        · let S : Finset (LadderV false r d) :=
            (Finset.univ.filter fun b : Fin 10 => petGad.Adj u b).image LadderV.left
          apply hcard_eq S
          · intro w
            simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hadj
              rcases hadj with (⟨a, b, h1, rfl, hab⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨_, _, h1, _, _⟩) |
                  ⟨t, ht, b, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
              · cases h1; exact ⟨b, hab, rfl⟩
              · cases h1
              · cases h1
              · have hst := congrArg stageOf h1; rw [stageOf_railV] at hst; simp [stageOf] at hst
                subst hst; simp [railV, leftTerm] at h1; cases b <;> simp at h1 <;> contradiction
              · have hst := congrArg stageOf h1; rw [stageOf_railV] at hst; simp [stageOf] at hst
              · cases h1
              · cases h1
              · cases h1
              · cases h1
            · rintro ⟨b, hab, rfl⟩
              left; left; exact ⟨u, b, rfl, rfl, hab⟩
          · rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
            exact petGad_deg_inner u hu0 hu1
  | midRail k b =>
    let wL : LadderV hasK4 r d := railV k.val (by omega) b
    let wR : LadderV hasK4 r d := railV (k.val + 2) (by omega) b
    let wP : LadderV hasK4 r d := .midPet k (if b then 1 else 0)
    have hme : (LadderV.midRail k b : LadderV hasK4 r d) = railV (k.val + 1) (by omega) b := by
      unfold railV
      split_ifs <;> try omega
      rfl
    apply hcard_eq {wL, wR, wP}
    · intro w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hadj
        rcases hadj with (⟨_, _, h1, _, _⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨_, _, h1, _, _⟩) |
            hrail | ⟨k', b', ⟨h1, rfl⟩ | ⟨_, h1⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
        · cases h1
        · cases h1
        · cases h1
        · rw [hme, hrail_adj] at hrail
          rcases hrail with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · left; congr 1
          · right; left; congr 1
        · cases h1; right; right; rfl
        · cases h1
        · cases h1
        · cases h1
      · rintro (rfl | rfl | rfl)
        · right; left; rw [hme, hrail_adj]; left; exact ⟨by omega, by congr 1⟩
        · right; left; rw [hme, hrail_adj]; right; exact ⟨by omega, by congr 1⟩
        · right; right; left; exact ⟨k, b, Or.inl ⟨rfl, rfl⟩⟩
    · have hne1 : wL ≠ wR := fun h => by have := (railV_inj h).1; omega
      have hne2 : wL ≠ wP := by
        intro h; have := congrArg stageOf h; rw [stageOf_railV] at this; simp [wP, stageOf] at this; try omega
      have hne3 : wR ≠ wP := by
        intro h; have := congrArg stageOf h; rw [stageOf_railV] at this; simp [wP, stageOf] at this; try omega
      rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
          Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
  | midPet k u =>
    by_cases hu0 : u = 0
    · subst hu0
      apply hcard_eq {.midPet k 4, .midPet k 5, .midRail k false}
      · intro w
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hadj
          rcases hadj with (⟨_, _, h1, _, _⟩ | ⟨k', a, b, h1, rfl, hab⟩ | ⟨_, _, h1, _, _⟩) |
              ⟨t, ht, b, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨k', b', ⟨h1, _⟩ | ⟨rfl, h1⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
          · cases h1
          · cases h1
            rcases (petGad_adj0 b).mp hab with rfl | rfl <;> simp
          · cases h1
          · unfold railV at h1; split_ifs at h1 <;> cases h1
          · unfold railV at h1; split_ifs at h1 <;> cases h1
          · cases h1
          · rcases LadderV.midPet.inj h1 with ⟨rfl, hb'⟩
            cases b'
            · right; right; rfl
            · exact absurd hb' (by decide)
          · cases h1
          · cases h1
        · rintro (rfl | rfl | rfl)
          · left; right; left; exact ⟨k, 0, 4, rfl, rfl, (petGad_adj0 4).mpr (Or.inl rfl)⟩
          · left; right; left; exact ⟨k, 0, 5, rfl, rfl, (petGad_adj0 5).mpr (Or.inr rfl)⟩
          · right; right; left; exact ⟨k, false, Or.inr ⟨rfl, rfl⟩⟩
      · rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
            Finset.card_singleton]
    · by_cases hu1 : u = 1
      · subst hu1
        apply hcard_eq {.midPet k 2, .midPet k 6, .midRail k true}
        · intro w
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hadj
            rcases hadj with (⟨_, _, h1, _, _⟩ | ⟨k', a, b, h1, rfl, hab⟩ | ⟨_, _, h1, _, _⟩) |
                ⟨t, ht, b, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨k', b', ⟨h1, _⟩ | ⟨rfl, h1⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
            · cases h1
            · cases h1
              rcases (petGad_adj1 b).mp hab with rfl | rfl <;> simp
            · cases h1
            · unfold railV at h1; split_ifs at h1 <;> cases h1
            · unfold railV at h1; split_ifs at h1 <;> cases h1
            · cases h1
            · rcases LadderV.midPet.inj h1 with ⟨rfl, hb'⟩
              cases b'
              · exact absurd hb' (by decide)
              · right; right; rfl
            · cases h1
            · cases h1
          · rintro (rfl | rfl | rfl)
            · left; right; left; exact ⟨k, 1, 2, rfl, rfl, (petGad_adj1 2).mpr (Or.inl rfl)⟩
            · left; right; left; exact ⟨k, 1, 6, rfl, rfl, (petGad_adj1 6).mpr (Or.inr rfl)⟩
            · right; right; left; exact ⟨k, true, Or.inr ⟨rfl, rfl⟩⟩
        · rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
              Finset.card_singleton]
      · let S : Finset (LadderV hasK4 r d) :=
          (Finset.univ.filter fun b : Fin 10 => petGad.Adj u b).image (LadderV.midPet k)
        apply hcard_eq S
        · intro w
          simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hadj
            rcases hadj with (⟨_, _, h1, _, _⟩ | ⟨k', a, b, h1, rfl, hab⟩ | ⟨_, _, h1, _, _⟩) |
                ⟨t, ht, b, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨k', b', ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
            · cases h1
            · cases h1; exact ⟨b, hab, rfl⟩
            · cases h1
            · unfold railV at h1; split_ifs at h1 <;> cases h1
            · unfold railV at h1; split_ifs at h1 <;> cases h1
            · cases h1
            · rcases LadderV.midPet.inj h1 with ⟨rfl, hb'⟩; cases b' <;> simp_all
            · cases h1
            · cases h1
          · rintro ⟨b, hab, rfl⟩
            left; right; left; exact ⟨k, u, b, rfl, rfl, hab⟩
        · rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
          exact petGad_deg_inner u hu0 hu1
  | rung j b =>
    let wL : LadderV hasK4 r d := railV (r + j.val) (by omega) b
    let wR : LadderV hasK4 r d := railV (r + j.val + 2) (by omega) b
    let wO : LadderV hasK4 r d := .rung j (!b)
    have hme : (LadderV.rung j b : LadderV hasK4 r d) = railV (r + j.val + 1) (by omega) b := by
      unfold railV
      split_ifs <;> try omega
      congr 1; apply Fin.ext; simp
    apply hcard_eq {wL, wR, wO}
    · intro w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hadj
        rcases hadj with (⟨_, _, h1, _, _⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨_, _, h1, _, _⟩) |
            hrail | ⟨_, _, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨j', ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
        · cases h1
        · cases h1
        · cases h1
        · rw [hme, hrail_adj] at hrail
          rcases hrail with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · left; congr 1
          · right; left; congr 1
        · cases h1
        · cases h1
        · cases h1; right; right; rfl
        · cases h1; right; right; rfl
      · rintro (rfl | rfl | rfl)
        · right; left; rw [hme, hrail_adj]; left; exact ⟨by omega, by congr 1⟩
        · right; left; rw [hme, hrail_adj]; right; exact ⟨by omega, by congr 1⟩
        · right; right; right; cases b
          · exact ⟨j, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨j, Or.inr ⟨rfl, rfl⟩⟩
    · have hne1 : wL ≠ wR := fun h => by have := (railV_inj h).1; omega
      have hne2 : wL ≠ wO := by
        intro h; have := congrArg stageOf h; rw [stageOf_railV] at this; simp [wO, stageOf] at this; try omega
      have hne3 : wR ≠ wO := by
        intro h; have := congrArg stageOf h; rw [stageOf_railV] at this; simp [wO, stageOf] at this; try omega
      rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
          Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
  | right u =>
    by_cases hu0 : u = 0
    · subst hu0
      let wL : LadderV hasK4 r d := railV (r + d.val) (by omega) false
      have hme : (LadderV.right 0 : LadderV hasK4 r d) = railV (r + d.val + 1) (by omega) false := by
        unfold railV; split_ifs <;> try omega
        rfl
      apply hcard_eq {.right 4, .right 5, wL}
      · intro w
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hadj
          rcases hadj with (⟨_, _, h1, _, _⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨a, b, h1, rfl, hab⟩) |
              hrail | ⟨_, _, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
          · cases h1
          · cases h1
          · cases h1
            rcases (petGad_adj0 b).mp hab with rfl | rfl <;> simp
          · rw [hme, hrail_adj] at hrail
            rcases hrail with ⟨_, rfl⟩ | ⟨h, _⟩
            · right; right; congr 1
            · omega
          · cases h1
          · cases h1
          · cases h1
          · cases h1
        · rintro (rfl | rfl | rfl)
          · left; right; right; exact ⟨0, 4, rfl, rfl, (petGad_adj0 4).mpr (Or.inl rfl)⟩
          · left; right; right; exact ⟨0, 5, rfl, rfl, (petGad_adj0 5).mpr (Or.inr rfl)⟩
          · right; left; rw [hme, hrail_adj]; left; exact ⟨by omega, by congr 1⟩
      · have hne1 : (LadderV.right (4 : Fin 10) : LadderV hasK4 r d) ≠ .right 5 := by intro h; cases h
        have hne2 : (LadderV.right (4 : Fin 10) : LadderV hasK4 r d) ≠ wL := by
          intro h; have := congrArg stageOf h; rw [stageOf_railV] at this; simp [stageOf] at this; try omega
        have hne3 : (LadderV.right (5 : Fin 10) : LadderV hasK4 r d) ≠ wL := by
          intro h; have := congrArg stageOf h; rw [stageOf_railV] at this; simp [stageOf] at this; try omega
        rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
            Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
    · by_cases hu1 : u = 1
      · subst hu1
        let wL : LadderV hasK4 r d := railV (r + d.val) (by omega) true
        have hme : (LadderV.right 1 : LadderV hasK4 r d) = railV (r + d.val + 1) (by omega) true := by
          simp only [railV, show ¬(r + d.val + 1 = 0) by omega, show ¬(r + d.val + 1 ≤ r) by omega,
            show ¬(r + d.val + 1 ≤ r + d.val) by omega, ↓reduceDIte, ↓reduceIte]
        apply hcard_eq {.right 2, .right 6, wL}
        · intro w
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hadj
            rcases hadj with (⟨_, _, h1, _, _⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨a, b, h1, rfl, hab⟩) |
                hrail | ⟨_, _, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
            · cases h1
            · cases h1
            · cases h1
              rcases (petGad_adj1 b).mp hab with rfl | rfl <;> simp
            · rw [hme, hrail_adj] at hrail
              rcases hrail with ⟨_, rfl⟩ | ⟨h, _⟩
              · right; right; congr 1
              · omega
            · cases h1
            · cases h1
            · cases h1
            · cases h1
          · rintro (rfl | rfl | rfl)
            · left; right; right; exact ⟨1, 2, rfl, rfl, (petGad_adj1 2).mpr (Or.inl rfl)⟩
            · left; right; right; exact ⟨1, 6, rfl, rfl, (petGad_adj1 6).mpr (Or.inr rfl)⟩
            · right; left; rw [hme, hrail_adj]; left; exact ⟨by omega, by congr 1⟩
        · have hne1 : (LadderV.right (2 : Fin 10) : LadderV hasK4 r d) ≠ .right 6 := by intro h; cases h
          have hne2 : (LadderV.right (2 : Fin 10) : LadderV hasK4 r d) ≠ wL := by
            intro h; have := congrArg stageOf h; rw [stageOf_railV] at this; simp [stageOf] at this; try omega
          have hne3 : (LadderV.right (6 : Fin 10) : LadderV hasK4 r d) ≠ wL := by
            intro h; have := congrArg stageOf h; rw [stageOf_railV] at this; simp [stageOf] at this; try omega
          rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
              Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
      · let S : Finset (LadderV hasK4 r d) :=
          (Finset.univ.filter fun b : Fin 10 => petGad.Adj u b).image LadderV.right
        apply hcard_eq S
        · intro w
          simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hadj
            rcases hadj with (⟨_, _, h1, _, _⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨a, b, h1, rfl, hab⟩) |
                ⟨t, ht, b, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
            · cases h1
            · cases h1
            · cases h1; exact ⟨b, hab, rfl⟩
            · have hst := congrArg stageOf h1; rw [stageOf_railV] at hst; simp [stageOf] at hst; omega
            · have hst := congrArg stageOf h1; rw [stageOf_railV] at hst; simp [stageOf] at hst
              simp only [railV, show ¬(t + 1 = 0) by omega, show ¬(t + 1 ≤ r) by omega,
                show ¬(t + 1 ≤ r + d.val) by omega, ↓reduceDIte] at h1
              cases b <;> simp at h1 <;> contradiction
            · cases h1
            · cases h1
            · cases h1
            · cases h1
          · rintro ⟨b, hab, rfl⟩
            left; right; right; exact ⟨u, b, rfl, rfl, hab⟩
        · rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
          exact petGad_deg_inner u hu0 hu1

-- Remaining subgraph after deleting gadget matchings (cL, cM, cR) and ALL rungs
private def leftRemAdj (hasK4 : Bool) (cL : Bool) :
    Fin (if hasK4 then 4 else 10) → Fin (if hasK4 then 4 else 10) → Prop :=
  match hasK4 with
  | true => (k4GadRem cL).Adj
  | false => (petGadRem cL).Adj

private def ladderRemGraph (hasK4 : Bool) (r : ℕ) (d : Fin 3)
    (cL : Bool) (cM : Fin r → Bool) (cR : Bool) : SimpleGraph (LadderV hasK4 r d) where
  Adj u v :=
    ((∃ a b, u = .left a ∧ v = .left b ∧ leftRemAdj hasK4 cL a b) ∨
     (∃ k a b, u = .midPet k a ∧ v = .midPet k b ∧ (petGadRem (cM k)).Adj a b) ∨
     (∃ a b, u = .right a ∧ v = .right b ∧ (petGadRem cR).Adj a b)) ∨
    isRailEdge u v ∨ isAttachEdge u v
  symm := ⟨fun u v h => by
    rcases h with (⟨a, b, rfl, rfl, hab⟩ | ⟨k, a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩) |
        ⟨t, ht, b, h1 | h2⟩ | ⟨k, b, h1 | h2⟩
    · left; left; refine ⟨b, a, rfl, rfl, ?_⟩; cases hasK4 <;> exact hab.symm
    · left; right; left; exact ⟨k, b, a, rfl, rfl, hab.symm⟩
    · left; right; right; exact ⟨b, a, rfl, rfl, hab.symm⟩
    · right; left; exact ⟨t, ht, b, Or.inr h1⟩
    · right; left; exact ⟨t, ht, b, Or.inl h2⟩
    · right; right; exact ⟨k, b, Or.inr h1⟩
    · right; right; exact ⟨k, b, Or.inl h2⟩⟩
  loopless := ⟨fun u h => by
    rcases h with (⟨a, b, h1, h2, hab⟩ | ⟨k, a, b, h1, h2, hab⟩ | ⟨a, b, h1, h2, hab⟩) |
        ⟨t, ht, b, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨k, b, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · cases h1.symm.trans h2
      cases hasK4
      · exact (petGadRem cL).loopless.irrefl _ hab
      · exact (k4GadRem cL).loopless.irrefl _ hab
    · cases h1.symm.trans h2; exact (petGadRem (cM k)).loopless.irrefl _ hab
    · cases h1.symm.trans h2; exact (petGadRem cR).loopless.irrefl _ hab
    · have := (railV_inj (h1.symm.trans h2)).1; omega
    · have := (railV_inj (h1.symm.trans h2)).1; omega
    · cases h1.symm.trans h2
    · cases h1.symm.trans h2⟩

-- Prove ladderRemGraph is connected AND stays connected after removing ANY single vertex z!
private lemma ladderRemGraph_2conn (hasK4 : Bool) (r : ℕ) (d : Fin 3)
    (cL : Bool) (cM : Fin r → Bool) (cR : Bool) :
    (ladderRemGraph hasK4 r d cL cM cR).Connected ∧
    ∀ z : LadderV hasK4 r d,
      ((ladderRemGraph hasK4 r d cL cM cR).induce ({z}ᶜ : Set (LadderV hasK4 r d))).Connected := by
  let H := ladderRemGraph hasK4 r d cL cM cR
  let M_stage := r + d.val + 1
  -- Walk along a rail segment avoiding any vertex with stage outside [t₁, t₂]
  have hrail_seg : ∀ (z : LadderV hasK4 r d) (b : Bool) (t₁ t₂ : ℕ)
      (ht₁ : t₁ ≤ M_stage) (ht₂ : t₂ ≤ M_stage) (hle : t₁ ≤ t₂)
      (havoid : ∀ t (ht : t ≤ M_stage), t₁ ≤ t → t ≤ t₂ → railV t ht b ≠ z),
      (H.induce ({z}ᶜ : Set (LadderV hasK4 r d))).Reachable
        ⟨railV t₁ ht₁ b, havoid t₁ ht₁ le_rfl hle⟩
        ⟨railV t₂ ht₂ b, havoid t₂ ht₂ hle le_rfl⟩ := by
    intro z b t₁ t₂ ht₁ ht₂ hle havoid
    induction t₂ with
    | zero =>
      have : t₁ = 0 := by omega
      subst this; exact Reachable.refl _
    | succ t ih =>
      by_cases heq : t₁ = t + 1
      · subst heq; exact Reachable.refl _
      · have hle' : t₁ ≤ t := by omega
        have ht' : t ≤ M_stage := by omega
        have h1 := ih ht' hle' (fun s hs hs1 hs2 => havoid s hs hs1 (by omega))
        have hadj : (H.induce ({z}ᶜ : Set (LadderV hasK4 r d))).Adj
            ⟨railV t ht' b, havoid t ht' hle' (by omega)⟩
            ⟨railV (t + 1) ht₂ b, havoid (t + 1) ht₂ hle le_rfl⟩ := by
          right; left; exact ⟨t, ht₂, b, Or.inl ⟨rfl, rfl⟩⟩
        exact h1.trans hadj.reachable
  -- Reachability inside an intact gadget (not containing z)
  have hleft_intact : ∀ (z : LadderV hasK4 r d) (hz : ∀ a, z ≠ .left a),
      ∀ a b, (H.induce ({z}ᶜ : Set (LadderV hasK4 r d))).Reachable
        ⟨.left a, (hz a).symm⟩ ⟨.left b, (hz b).symm⟩ := by
    intro z hz a b
    cases hasK4
    · obtain ⟨w⟩ := (petGadRem_conn cL).preconnected a b
      let φ : petGadRem cL →g H.induce ({z}ᶜ : Set (LadderV false r d)) :=
        ⟨fun x => ⟨.left x, (hz x).symm⟩, fun hab => Or.inl (Or.inl ⟨_, _, rfl, rfl, hab⟩)⟩
      exact ⟨w.map φ⟩
    · obtain ⟨w⟩ := (k4GadRem_conn cL).preconnected a b
      let φ : k4GadRem cL →g H.induce ({z}ᶜ : Set (LadderV true r d)) :=
        ⟨fun x => ⟨.left x, (hz x).symm⟩, fun hab => Or.inl (Or.inl ⟨_, _, rfl, rfl, hab⟩)⟩
      exact ⟨w.map φ⟩
  have hright_intact : ∀ (z : LadderV hasK4 r d) (hz : ∀ a, z ≠ .right a),
      ∀ a b, (H.induce ({z}ᶜ : Set (LadderV hasK4 r d))).Reachable
        ⟨.right a, (hz a).symm⟩ ⟨.right b, (hz b).symm⟩ := by
    intro z hz a b
    obtain ⟨w⟩ := (petGadRem_conn cR).preconnected a b
    let φ : petGadRem cR →g H.induce ({z}ᶜ : Set (LadderV hasK4 r d)) :=
      ⟨fun x => ⟨.right x, (hz x).symm⟩, fun hab => Or.inl (Or.inr (Or.inr ⟨_, _, rfl, rfl, hab⟩))⟩
    exact ⟨w.map φ⟩
  have hmid_intact : ∀ (z : LadderV hasK4 r d) (k : Fin r) (hz : ∀ a, z ≠ .midPet k a),
      ∀ a b, (H.induce ({z}ᶜ : Set (LadderV hasK4 r d))).Reachable
        ⟨.midPet k a, (hz a).symm⟩ ⟨.midPet k b, (hz b).symm⟩ := by
    intro z k hz a b
    obtain ⟨w⟩ := (petGadRem_conn (cM k)).preconnected a b
    let φ : petGadRem (cM k) →g H.induce ({z}ᶜ : Set (LadderV hasK4 r d)) :=
      ⟨fun x => ⟨.midPet k x, (hz x).symm⟩, fun hab => Or.inl (Or.inr (Or.inl ⟨k, _, _, rfl, rfl, hab⟩))⟩
    exact ⟨w.map φ⟩
  -- First prove deletion of any z leaves a connected graph, then H.Connected follows immediately!
  have hdel : ∀ z : LadderV hasK4 r d,
      (H.induce ({z}ᶜ : Set (LadderV hasK4 r d))).Connected := by
    intro z
    have hconn_of_hub : ∀ (hub : {x : LadderV hasK4 r d // x ∈ ({z}ᶜ : Set (LadderV hasK4 r d))}),
        (∀ x : {x : LadderV hasK4 r d // x ∈ ({z}ᶜ : Set (LadderV hasK4 r d))},
          (H.induce ({z}ᶜ : Set (LadderV hasK4 r d))).Reachable x hub) →
        (H.induce ({z}ᶜ : Set (LadderV hasK4 r d))).Connected := by
      intro hub hreach
      have : Nonempty {x : LadderV hasK4 r d // x ∈ ({z}ᶜ : Set (LadderV hasK4 r d))} := ⟨hub⟩
      exact ⟨fun u v => (hreach u).trans (hreach v).symm⟩
    -- Helper: railV 0 b = left (leftTerm hasK4 b), railV M_stage b = right (if b then 1 else 0)
    have hrail0 : ∀ b, railV (hasK4 := hasK4) (r := r) (d := d) 0 (by omega) b = .left (leftTerm hasK4 b) := by
      intro b; simp [railV]
    have hrailM : ∀ b, railV (hasK4 := hasK4) (r := r) (d := d) M_stage (by omega) b = .right (if b then 1 else 0) := by
      intro b; dsimp only [M_stage]
      simp only [railV, show ¬(r + d.val + 1 = 0) by omega, show ¬(r + d.val + 1 ≤ r) by omega,
        show ¬(r + d.val + 1 ≤ r + d.val) by omega, ↓reduceDIte]
    have hrailMid : ∀ (k : Fin r) b,
        railV (hasK4 := hasK4) (r := r) (d := d) (k.val + 1) (by omega) b = .midRail k b := by
      intro k b; unfold railV; split_ifs <;> try omega
      rfl
    have hrailRung : ∀ (j : Fin d.val) b,
        railV (hasK4 := hasK4) (r := r) (d := d) (r + j.val + 1) (by omega) b = .rung j b := by
      intro j b; unfold railV; split_ifs <;> try omega
      congr 1; apply Fin.ext; simp
    cases z with
    | left u =>
      -- Hub is right 0; both rails from stage 1..M_stage and right are intact!
      have hne_r0 : (LadderV.right 0 : LadderV hasK4 r d) ≠ .left u := by intro h; cases h
      apply hconn_of_hub ⟨.right 0, hne_r0⟩
      have hright_all : ∀ (a : Fin 10) (ha : (LadderV.right a : LadderV hasK4 r d) ≠ .left u),
          (H.induce ({LadderV.left u}ᶜ : Set _)).Reachable ⟨.right a, ha⟩ ⟨.right 0, hne_r0⟩ :=
        fun a _ => hright_intact (.left u) (fun _ h => by cases h) a 0
      have hrail_ge1 : ∀ (t : ℕ) (ht : t ≤ M_stage) (ht1 : 1 ≤ t) (b : Bool)
          (hneq : railV (hasK4 := hasK4) (r := r) (d := d) t ht b ≠ .left u),
          (H.induce ({LadderV.left u}ᶜ : Set _)).Reachable ⟨railV t ht b, hneq⟩ ⟨.right 0, hne_r0⟩ := by
        intro t ht ht1 b hneq
        have hav : ∀ s (hs : s ≤ M_stage), t ≤ s → s ≤ M_stage →
            railV (hasK4 := hasK4) (r := r) (d := d) s hs b ≠ .left u := by
          intro s hs hs1 _ heq
          have := congrArg stageOf heq; rw [stageOf_railV] at this; simp [stageOf] at this; try omega
        have h1 := hrail_seg (.left u) b t M_stage ht le_rfl ht hav
        have h2 : (H.induce ({LadderV.left u}ᶜ : Set _)).Reachable
            ⟨railV M_stage le_rfl b, hav M_stage le_rfl ht le_rfl⟩ ⟨.right 0, hne_r0⟩ := by
          have heq : (⟨railV M_stage le_rfl b, hav M_stage le_rfl ht le_rfl⟩ :
              {x : LadderV hasK4 r d // x ∈ ({LadderV.left u}ᶜ : Set _)}) =
              ⟨.right (if b then 1 else 0), by intro h; cases h⟩ := Subtype.ext (hrailM b)
          rw [heq]; exact hright_all _ _
        exact h1.trans h2
      rintro ⟨x, hx⟩
      cases x with
      | right a => exact hright_all a hx
      | midRail k b =>
        have heq : (⟨.midRail k b, hx⟩ : {x : LadderV hasK4 r d // x ∈ ({LadderV.left u}ᶜ : Set _)}) =
            ⟨railV (k.val + 1) (by omega) b, by rw [hrailMid]; exact hx⟩ := Subtype.ext (hrailMid k b).symm
        rw [heq]; exact hrail_ge1 (k.val + 1) (by omega) (by omega) b _
      | rung j b =>
        have heq : (⟨.rung j b, hx⟩ : {x : LadderV hasK4 r d // x ∈ ({LadderV.left u}ᶜ : Set _)}) =
            ⟨railV (r + j.val + 1) (by omega) b, by rw [hrailRung]; exact hx⟩ := Subtype.ext (hrailRung j b).symm
        rw [heq]; exact hrail_ge1 (r + j.val + 1) (by omega) (by omega) b _
      | midPet k a =>
        have h1 := hmid_intact (.left u) k (fun _ h => by cases h) a 0
        have h2 : (H.induce ({LadderV.left u}ᶜ : Set _)).Adj
            ⟨.midPet k 0, by intro h; cases h⟩ ⟨.midRail k false, by intro h; cases h⟩ := by
          right; right; exact ⟨k, false, Or.inr ⟨rfl, rfl⟩⟩
        have h3 : (H.induce ({LadderV.left u}ᶜ : Set _)).Reachable
            ⟨.midRail k false, by intro h; cases h⟩ ⟨.right 0, hne_r0⟩ := by
          have heq : (⟨.midRail k false, by intro h; cases h⟩ :
              {x : LadderV hasK4 r d // x ∈ ({LadderV.left u}ᶜ : Set _)}) =
              ⟨railV (k.val + 1) (by omega) false, by rw [hrailMid]; intro h; cases h⟩ :=
            Subtype.ext (hrailMid k false).symm
          rw [heq]; exact hrail_ge1 (k.val + 1) (by omega) (by omega) false _
        exact h1.trans (h2.reachable.trans h3)
      | left a =>
        have hau : a ≠ u := fun h => hx (congrArg LadderV.left h)
        have hstep_b : ∀ (b : Bool) (hb : leftTerm hasK4 b ≠ u),
            (H.induce ({LadderV.left u}ᶜ : Set _)).Reachable
              ⟨.left (leftTerm hasK4 b), fun h => hb (by cases h; rfl)⟩ ⟨.right 0, hne_r0⟩ := by
          intro b hb
          have hadj : (H.induce ({LadderV.left u}ᶜ : Set _)).Adj
              ⟨.left (leftTerm hasK4 b), fun h => hb (by cases h; rfl)⟩
              ⟨railV 1 (by omega) b, by
                intro heq; have := congrArg stageOf heq; rw [stageOf_railV] at this; simp [stageOf] at this⟩ := by
            right; left; exact ⟨0, by omega, b, Or.inl ⟨(hrail0 b).symm, rfl⟩⟩
          exact hadj.reachable.trans (hrail_ge1 1 (by omega) le_rfl b _)
        cases hasK4 with
        | true =>
          rcases k4GadRem_reach_terminal cL u a hau with ⟨h0, ⟨w⟩⟩ | ⟨h1, ⟨w⟩⟩
          · let φ : (k4GadRem cL).induce ({u}ᶜ : Set (Fin 4)) →g
                H.induce ({LadderV.left u}ᶜ : Set _) :=
              ⟨fun p => ⟨.left p.1, fun h => p.2 (LadderV.left.inj h)⟩,
               fun hab => Or.inl (Or.inl ⟨_, _, rfl, rfl, hab⟩)⟩
            exact Reachable.trans ⟨w.map φ⟩ (hstep_b false h0)
          · let φ : (k4GadRem cL).induce ({u}ᶜ : Set (Fin 4)) →g
                H.induce ({LadderV.left u}ᶜ : Set _) :=
              ⟨fun p => ⟨.left p.1, fun h => p.2 (LadderV.left.inj h)⟩,
               fun hab => Or.inl (Or.inl ⟨_, _, rfl, rfl, hab⟩)⟩
            exact Reachable.trans ⟨w.map φ⟩ (hstep_b true h1)
        | false =>
          rcases petGadRem_reach_terminal cL u a hau with ⟨h0, ⟨w⟩⟩ | ⟨h1, ⟨w⟩⟩
          · let φ : (petGadRem cL).induce ({u}ᶜ : Set (Fin 10)) →g
                H.induce ({LadderV.left u}ᶜ : Set _) :=
              ⟨fun p => ⟨.left p.1, fun h => p.2 (LadderV.left.inj h)⟩,
               fun hab => Or.inl (Or.inl ⟨_, _, rfl, rfl, hab⟩)⟩
            exact Reachable.trans ⟨w.map φ⟩ (hstep_b false h0)
          · let φ : (petGadRem cL).induce ({u}ᶜ : Set (Fin 10)) →g
                H.induce ({LadderV.left u}ᶜ : Set _) :=
              ⟨fun p => ⟨.left p.1, fun h => p.2 (LadderV.left.inj h)⟩,
               fun hab => Or.inl (Or.inl ⟨_, _, rfl, rfl, hab⟩)⟩
            exact Reachable.trans ⟨w.map φ⟩ (hstep_b true h1)
    | right u =>
      -- Symmetric! Hub is left (leftTerm hasK4 false)
      have hne_l0 : (LadderV.left (leftTerm hasK4 false) : LadderV hasK4 r d) ≠ .right u := by intro h; cases h
      apply hconn_of_hub ⟨.left (leftTerm hasK4 false), hne_l0⟩
      have hleft_all : ∀ (a : Fin (if hasK4 then 4 else 10))
          (ha : (LadderV.left a : LadderV hasK4 r d) ≠ .right u),
          (H.induce ({LadderV.right u}ᶜ : Set _)).Reachable ⟨.left a, ha⟩ ⟨.left (leftTerm hasK4 false), hne_l0⟩ :=
        fun a _ => hleft_intact (.right u) (fun _ h => by cases h) a (leftTerm hasK4 false)
      have hrail_ltM : ∀ (t : ℕ) (ht : t < M_stage) (b : Bool)
          (hneq : railV (hasK4 := hasK4) (r := r) (d := d) t (by omega) b ≠ .right u),
          (H.induce ({LadderV.right u}ᶜ : Set _)).Reachable ⟨railV t (by omega) b, hneq⟩
            ⟨.left (leftTerm hasK4 false), hne_l0⟩ := by
        intro t ht b hneq
        have hav : ∀ s (hs : s ≤ M_stage), 0 ≤ s → s ≤ t →
            railV (hasK4 := hasK4) (r := r) (d := d) s hs b ≠ .right u := by
          intro s hs _ hs2 heq
          have := congrArg stageOf heq; rw [stageOf_railV] at this; simp [stageOf] at this; try omega
        have h1 := (hrail_seg (.right u) b 0 t (by omega) (by omega) (Nat.zero_le t) hav).symm
        have h2 : (H.induce ({LadderV.right u}ᶜ : Set _)).Reachable
            ⟨railV 0 (by omega) b, hav 0 (by omega) le_rfl (Nat.zero_le t)⟩
            ⟨.left (leftTerm hasK4 false), hne_l0⟩ := by
          have heq : (⟨railV 0 (by omega) b, hav 0 (by omega) le_rfl (Nat.zero_le t)⟩ :
              {x : LadderV hasK4 r d // x ∈ ({LadderV.right u}ᶜ : Set _)}) =
              ⟨.left (leftTerm hasK4 b), by intro h; cases h⟩ := Subtype.ext (hrail0 b)
          rw [heq]; exact hleft_all _ _
        exact h1.trans h2
      rintro ⟨x, hx⟩
      cases x with
      | left a => exact hleft_all a hx
      | midRail k b =>
        have heq : (⟨.midRail k b, hx⟩ : {x : LadderV hasK4 r d // x ∈ ({LadderV.right u}ᶜ : Set _)}) =
            ⟨railV (k.val + 1) (by omega) b, by rw [hrailMid]; exact hx⟩ := Subtype.ext (hrailMid k b).symm
        rw [heq]; exact hrail_ltM (k.val + 1) (by omega) b _
      | rung j b =>
        have heq : (⟨.rung j b, hx⟩ : {x : LadderV hasK4 r d // x ∈ ({LadderV.right u}ᶜ : Set _)}) =
            ⟨railV (r + j.val + 1) (by omega) b, by rw [hrailRung]; exact hx⟩ := Subtype.ext (hrailRung j b).symm
        rw [heq]; exact hrail_ltM (r + j.val + 1) (by omega) b _
      | midPet k a =>
        have h1 := hmid_intact (.right u) k (fun _ h => by cases h) a 0
        have h2 : (H.induce ({LadderV.right u}ᶜ : Set _)).Adj
            ⟨.midPet k 0, by intro h; cases h⟩ ⟨.midRail k false, by intro h; cases h⟩ := by
          right; right; exact ⟨k, false, Or.inr ⟨rfl, rfl⟩⟩
        have h3 : (H.induce ({LadderV.right u}ᶜ : Set _)).Reachable
            ⟨.midRail k false, by intro h; cases h⟩ ⟨.left (leftTerm hasK4 false), hne_l0⟩ := by
          have heq : (⟨.midRail k false, by intro h; cases h⟩ :
              {x : LadderV hasK4 r d // x ∈ ({LadderV.right u}ᶜ : Set _)}) =
              ⟨railV (k.val + 1) (by omega) false, by rw [hrailMid]; intro h; cases h⟩ :=
            Subtype.ext (hrailMid k false).symm
          rw [heq]; exact hrail_ltM (k.val + 1) (by omega) false _
        exact h1.trans (h2.reachable.trans h3)
      | right a =>
        have hau : a ≠ u := fun h => hx (congrArg LadderV.right h)
        have hstep_b : ∀ (b : Bool) (hb : (if b then (1 : Fin 10) else 0) ≠ u),
            (H.induce ({LadderV.right u}ᶜ : Set _)).Reachable
              ⟨.right (if b then 1 else 0), fun h => hb (by cases h; rfl)⟩
              ⟨.left (leftTerm hasK4 false), hne_l0⟩ := by
          intro b hb
          have hadj : (H.induce ({LadderV.right u}ᶜ : Set _)).Adj
              ⟨.right (if b then 1 else 0), fun h => hb (by cases h; rfl)⟩
              ⟨railV (r + d.val) (by omega) b, by
                intro heq; have := congrArg stageOf heq; rw [stageOf_railV] at this; simp [stageOf] at this⟩ := by
            right; left; exact ⟨r + d.val, by omega, b, Or.inr ⟨rfl, (hrailM b).symm⟩⟩
          exact hadj.reachable.trans (hrail_ltM (r + d.val) (by omega) b _)
        rcases petGadRem_reach_terminal cR u a hau with ⟨h0, ⟨w⟩⟩ | ⟨h1, ⟨w⟩⟩
        · let φ : (petGadRem cR).induce ({u}ᶜ : Set (Fin 10)) →g
              H.induce ({LadderV.right u}ᶜ : Set _) :=
            ⟨fun p => ⟨.right p.1, fun h => p.2 (LadderV.right.inj h)⟩,
             fun hab => Or.inl (Or.inr (Or.inr ⟨_, _, rfl, rfl, hab⟩))⟩
          exact Reachable.trans ⟨w.map φ⟩ (hstep_b false h0)
        · let φ : (petGadRem cR).induce ({u}ᶜ : Set (Fin 10)) →g
              H.induce ({LadderV.right u}ᶜ : Set _) :=
            ⟨fun p => ⟨.right p.1, fun h => p.2 (LadderV.right.inj h)⟩,
             fun hab => Or.inl (Or.inr (Or.inr ⟨_, _, rfl, rfl, hab⟩))⟩
          exact Reachable.trans ⟨w.map φ⟩ (hstep_b true h1)
    | midPet k₀ u =>
      -- Both rails and left and right are completely intact! Hub is left (leftTerm hasK4 false)
      have hne_l0 : (LadderV.left (leftTerm hasK4 false) : LadderV hasK4 r d) ≠ .midPet k₀ u := by intro h; cases h
      apply hconn_of_hub ⟨.left (leftTerm hasK4 false), hne_l0⟩
      have hleft_all : ∀ (a : Fin (if hasK4 then 4 else 10))
          (ha : (LadderV.left a : LadderV hasK4 r d) ≠ .midPet k₀ u),
          (H.induce ({LadderV.midPet k₀ u}ᶜ : Set _)).Reachable ⟨.left a, ha⟩ ⟨.left (leftTerm hasK4 false), hne_l0⟩ :=
        fun a _ => hleft_intact (.midPet k₀ u) (fun _ h => by cases h) a (leftTerm hasK4 false)
      have hrail_all : ∀ (t : ℕ) (ht : t ≤ M_stage) (b : Bool)
          (hneq : railV (hasK4 := hasK4) (r := r) (d := d) t ht b ≠ .midPet k₀ u),
          (H.induce ({LadderV.midPet k₀ u}ᶜ : Set _)).Reachable ⟨railV t ht b, hneq⟩
            ⟨.left (leftTerm hasK4 false), hne_l0⟩ := by
        intro t ht b hneq
        have hav : ∀ s (hs : s ≤ M_stage), 0 ≤ s → s ≤ t →
            railV (hasK4 := hasK4) (r := r) (d := d) s hs b ≠ .midPet k₀ u := by
          intro s hs _ _ heq; unfold railV at heq; split_ifs at heq <;> cases heq
        have h1 := (hrail_seg (.midPet k₀ u) b 0 t (by omega) ht (Nat.zero_le t) hav).symm
        have h2 : (H.induce ({LadderV.midPet k₀ u}ᶜ : Set _)).Reachable
            ⟨railV 0 (by omega) b, hav 0 (by omega) le_rfl (Nat.zero_le t)⟩
            ⟨.left (leftTerm hasK4 false), hne_l0⟩ := by
          have heq : (⟨railV 0 (by omega) b, hav 0 (by omega) le_rfl (Nat.zero_le t)⟩ :
              {x : LadderV hasK4 r d // x ∈ ({LadderV.midPet k₀ u}ᶜ : Set _)}) =
              ⟨.left (leftTerm hasK4 b), by intro h; cases h⟩ := Subtype.ext (hrail0 b)
          rw [heq]; exact hleft_all _ _
        exact h1.trans h2
      rintro ⟨x, hx⟩
      cases x with
      | left a => exact hleft_all a hx
      | midRail k b =>
        have heq : (⟨.midRail k b, hx⟩ : {x : LadderV hasK4 r d // x ∈ ({LadderV.midPet k₀ u}ᶜ : Set _)}) =
            ⟨railV (k.val + 1) (by omega) b, by rw [hrailMid]; exact hx⟩ := Subtype.ext (hrailMid k b).symm
        rw [heq]; exact hrail_all (k.val + 1) (by omega) b _
      | rung j b =>
        have heq : (⟨.rung j b, hx⟩ : {x : LadderV hasK4 r d // x ∈ ({LadderV.midPet k₀ u}ᶜ : Set _)}) =
            ⟨railV (r + j.val + 1) (by omega) b, by rw [hrailRung]; exact hx⟩ := Subtype.ext (hrailRung j b).symm
        rw [heq]; exact hrail_all (r + j.val + 1) (by omega) b _
      | right a =>
        have h1 := hright_intact (.midPet k₀ u) (fun _ h => by cases h) a 0
        have h2 : (H.induce ({LadderV.midPet k₀ u}ᶜ : Set _)).Reachable
            ⟨.right 0, by intro h; cases h⟩ ⟨.left (leftTerm hasK4 false), hne_l0⟩ := by
          have heq : (⟨.right 0, by intro h; cases h⟩ :
              {x : LadderV hasK4 r d // x ∈ ({LadderV.midPet k₀ u}ᶜ : Set _)}) =
              ⟨railV M_stage le_rfl false, by rw [hrailM]; intro h; cases h⟩ := Subtype.ext (hrailM false).symm
          rw [heq]; exact hrail_all M_stage le_rfl false _
        exact h1.trans h2
      | midPet k a =>
        have hstep_mid : ∀ (b : Bool) (hb : (LadderV.midPet k (if b then 1 else 0) : LadderV hasK4 r d) ≠ .midPet k₀ u),
            (H.induce ({LadderV.midPet k₀ u}ᶜ : Set _)).Reachable
              ⟨.midPet k (if b then 1 else 0), hb⟩ ⟨.left (leftTerm hasK4 false), hne_l0⟩ := by
          intro b hb
          have hadj : (H.induce ({LadderV.midPet k₀ u}ᶜ : Set _)).Adj
              ⟨.midPet k (if b then 1 else 0), hb⟩ ⟨.midRail k b, by intro h; cases h⟩ := by
            right; right; exact ⟨k, b, Or.inr ⟨rfl, rfl⟩⟩
          have h2 : (H.induce ({LadderV.midPet k₀ u}ᶜ : Set _)).Reachable
              ⟨.midRail k b, by intro h; cases h⟩ ⟨.left (leftTerm hasK4 false), hne_l0⟩ := by
            have heq : (⟨.midRail k b, by intro h; cases h⟩ :
                {x : LadderV hasK4 r d // x ∈ ({LadderV.midPet k₀ u}ᶜ : Set _)}) =
                ⟨railV (k.val + 1) (by omega) b, by rw [hrailMid]; intro h; cases h⟩ :=
              Subtype.ext (hrailMid k b).symm
            rw [heq]; exact hrail_all (k.val + 1) (by omega) b _
          exact hadj.reachable.trans h2
        by_cases hk : k = k₀
        · subst hk
          have hau : a ≠ u := fun h => hx (congrArg (LadderV.midPet k) h)
          rcases petGadRem_reach_terminal (cM k) u a hau with ⟨h0, ⟨w⟩⟩ | ⟨h1, ⟨w⟩⟩
          · let φ : (petGadRem (cM k)).induce ({u}ᶜ : Set (Fin 10)) →g
                H.induce ({LadderV.midPet k u}ᶜ : Set _) :=
              ⟨fun p => ⟨.midPet k p.1, fun h => p.2 (LadderV.midPet.inj h).2⟩,
               fun hab => Or.inl (Or.inr (Or.inl ⟨k, _, _, rfl, rfl, hab⟩))⟩
            exact Reachable.trans ⟨w.map φ⟩ (hstep_mid false (fun h => h0 (by cases h; rfl)))
          · let φ : (petGadRem (cM k)).induce ({u}ᶜ : Set (Fin 10)) →g
                H.induce ({LadderV.midPet k u}ᶜ : Set _) :=
              ⟨fun p => ⟨.midPet k p.1, fun h => p.2 (LadderV.midPet.inj h).2⟩,
               fun hab => Or.inl (Or.inr (Or.inl ⟨k, _, _, rfl, rfl, hab⟩))⟩
            exact Reachable.trans ⟨w.map φ⟩ (hstep_mid true (fun h => h1 (by cases h; rfl)))
        · have h1 := hmid_intact (.midPet k₀ u) k (fun _ h => hk (by cases h; rfl)) a 0
          exact h1.trans (hstep_mid false (fun h => hk (by cases h; rfl)))
    | midRail k₀ b₀ =>
      -- Opposite rail !b₀ AND left AND right are completely intact!
      have hne_l0 : (LadderV.left (leftTerm hasK4 (!b₀)) : LadderV hasK4 r d) ≠ .midRail k₀ b₀ := by intro h; cases h
      apply hconn_of_hub ⟨.left (leftTerm hasK4 (!b₀)), hne_l0⟩
      have hleft_all : ∀ (a : Fin (if hasK4 then 4 else 10))
          (ha : (LadderV.left a : LadderV hasK4 r d) ≠ .midRail k₀ b₀),
          (H.induce ({LadderV.midRail k₀ b₀}ᶜ : Set _)).Reachable ⟨.left a, ha⟩
            ⟨.left (leftTerm hasK4 (!b₀)), hne_l0⟩ :=
        fun a _ => hleft_intact (.midRail k₀ b₀) (fun _ h => by cases h) a (leftTerm hasK4 (!b₀))
      have hrail_opp : ∀ (t : ℕ) (ht : t ≤ M_stage)
          (hneq : railV (hasK4 := hasK4) (r := r) (d := d) t ht (!b₀) ≠ .midRail k₀ b₀),
          (H.induce ({LadderV.midRail k₀ b₀}ᶜ : Set _)).Reachable ⟨railV t ht (!b₀), hneq⟩
            ⟨.left (leftTerm hasK4 (!b₀)), hne_l0⟩ := by
        intro t ht hneq
        have hav : ∀ s (hs : s ≤ M_stage), 0 ≤ s → s ≤ t →
            railV (hasK4 := hasK4) (r := r) (d := d) s hs (!b₀) ≠ .midRail k₀ b₀ := by
          intro s hs _ _ heq
          rw [← hrailMid k₀ b₀] at heq
          have hb := (railV_inj heq).2; cases b₀ <;> simp at hb
        have h1 := (hrail_seg (.midRail k₀ b₀) (!b₀) 0 t (by omega) ht (Nat.zero_le t) hav).symm
        have h2 : (H.induce ({LadderV.midRail k₀ b₀}ᶜ : Set _)).Reachable
            ⟨railV 0 (by omega) (!b₀), hav 0 (by omega) le_rfl (Nat.zero_le t)⟩
            ⟨.left (leftTerm hasK4 (!b₀)), hne_l0⟩ := by
          have heq : (⟨railV 0 (by omega) (!b₀), hav 0 (by omega) le_rfl (Nat.zero_le t)⟩ :
              {x : LadderV hasK4 r d // x ∈ ({LadderV.midRail k₀ b₀}ᶜ : Set _)}) =
              ⟨.left (leftTerm hasK4 (!b₀)), hne_l0⟩ := Subtype.ext (hrail0 (!b₀))
          rw [heq]
        exact h1.trans h2
      have hright_all : ∀ (a : Fin 10)
          (ha : (LadderV.right a : LadderV hasK4 r d) ≠ .midRail k₀ b₀),
          (H.induce ({LadderV.midRail k₀ b₀}ᶜ : Set _)).Reachable ⟨.right a, ha⟩
            ⟨.left (leftTerm hasK4 (!b₀)), hne_l0⟩ := by
        intro a _
        have h1 := hright_intact (.midRail k₀ b₀) (fun _ h => by cases h) a (if !b₀ then 1 else 0)
        have h2 : (H.induce ({LadderV.midRail k₀ b₀}ᶜ : Set _)).Reachable
            ⟨.right (if !b₀ then 1 else 0), by intro h; cases h⟩ ⟨.left (leftTerm hasK4 (!b₀)), hne_l0⟩ := by
          have heq : (⟨.right (if !b₀ then 1 else 0), by intro h; cases h⟩ :
              {x : LadderV hasK4 r d // x ∈ ({LadderV.midRail k₀ b₀}ᶜ : Set _)}) =
              ⟨railV M_stage le_rfl (!b₀), by rw [hrailM]; intro h; cases h⟩ := Subtype.ext (hrailM (!b₀)).symm
          rw [heq]; exact hrail_opp M_stage le_rfl _
        exact h1.trans h2
      have hrail_same : ∀ (t : ℕ) (ht : t ≤ M_stage) (hne : t ≠ k₀.val + 1)
          (hneq : railV (hasK4 := hasK4) (r := r) (d := d) t ht b₀ ≠ .midRail k₀ b₀),
          (H.induce ({LadderV.midRail k₀ b₀}ᶜ : Set _)).Reachable ⟨railV t ht b₀, hneq⟩
            ⟨.left (leftTerm hasK4 (!b₀)), hne_l0⟩ := by
        intro t ht hne hneq
        by_cases hlt : t < k₀.val + 1
        · have hav : ∀ s (hs : s ≤ M_stage), 0 ≤ s → s ≤ t →
              railV (hasK4 := hasK4) (r := r) (d := d) s hs b₀ ≠ .midRail k₀ b₀ := by
            intro s hs _ hs2 heq; rw [← hrailMid k₀ b₀] at heq; have := (railV_inj heq).1; omega
          have h1 := (hrail_seg (.midRail k₀ b₀) b₀ 0 t (by omega) ht (Nat.zero_le t) hav).symm
          have h2 : (H.induce ({LadderV.midRail k₀ b₀}ᶜ : Set _)).Reachable
              ⟨railV 0 (by omega) b₀, hav 0 (by omega) le_rfl (Nat.zero_le t)⟩
              ⟨.left (leftTerm hasK4 (!b₀)), hne_l0⟩ := by
            have heq : (⟨railV 0 (by omega) b₀, hav 0 (by omega) le_rfl (Nat.zero_le t)⟩ :
                {x : LadderV hasK4 r d // x ∈ ({LadderV.midRail k₀ b₀}ᶜ : Set _)}) =
                ⟨.left (leftTerm hasK4 b₀), by intro h; cases h⟩ := Subtype.ext (hrail0 b₀)
            rw [heq]; exact hleft_all _ _
          exact h1.trans h2
        · have hgt : k₀.val + 1 < t := by omega
          have hav : ∀ s (hs : s ≤ M_stage), t ≤ s → s ≤ M_stage →
              railV (hasK4 := hasK4) (r := r) (d := d) s hs b₀ ≠ .midRail k₀ b₀ := by
            intro s hs hs1 _ heq; rw [← hrailMid k₀ b₀] at heq; have := (railV_inj heq).1; omega
          have h1 := hrail_seg (.midRail k₀ b₀) b₀ t M_stage ht le_rfl ht hav
          have h2 : (H.induce ({LadderV.midRail k₀ b₀}ᶜ : Set _)).Reachable
              ⟨railV M_stage le_rfl b₀, hav M_stage le_rfl ht le_rfl⟩
              ⟨.left (leftTerm hasK4 (!b₀)), hne_l0⟩ := by
            have heq : (⟨railV M_stage le_rfl b₀, hav M_stage le_rfl ht le_rfl⟩ :
                {x : LadderV hasK4 r d // x ∈ ({LadderV.midRail k₀ b₀}ᶜ : Set _)}) =
                ⟨.right (if b₀ then 1 else 0), by intro h; cases h⟩ := Subtype.ext (hrailM b₀)
            rw [heq]; exact hright_all _ _
          exact h1.trans h2
      rintro ⟨x, hx⟩
      cases x with
      | left a => exact hleft_all a hx
      | right a => exact hright_all a hx
      | midRail k b =>
        have heq : (⟨.midRail k b, hx⟩ : {x : LadderV hasK4 r d // x ∈ ({LadderV.midRail k₀ b₀}ᶜ : Set _)}) =
            ⟨railV (k.val + 1) (by omega) b, by rw [hrailMid]; exact hx⟩ := Subtype.ext (hrailMid k b).symm
        rw [heq]
        by_cases hb : b = b₀
        · subst hb
          have hk : k.val + 1 ≠ k₀.val + 1 := fun h => hx (by congr 1; apply Fin.ext; omega)
          exact hrail_same (k.val + 1) (by omega) hk _
        · have hb' : b = !b₀ := by cases b <;> cases b₀ <;> first | rfl | exact absurd rfl hb
          subst hb'; exact hrail_opp (k.val + 1) (by omega) _
      | rung j b =>
        have heq : (⟨.rung j b, hx⟩ : {x : LadderV hasK4 r d // x ∈ ({LadderV.midRail k₀ b₀}ᶜ : Set _)}) =
            ⟨railV (r + j.val + 1) (by omega) b, by rw [hrailRung]; exact hx⟩ := Subtype.ext (hrailRung j b).symm
        rw [heq]
        by_cases hb : b = b₀
        · subst hb; exact hrail_same (r + j.val + 1) (by omega) (by omega) _
        · have hb' : b = !b₀ := by cases b <;> cases b₀ <;> first | rfl | exact absurd rfl hb
          subst hb'; exact hrail_opp (r + j.val + 1) (by omega) _
      | midPet k a =>
        have h1 := hmid_intact (.midRail k₀ b₀) k (fun _ h => by cases h) a (if !b₀ then 1 else 0)
        have h2 : (H.induce ({LadderV.midRail k₀ b₀}ᶜ : Set _)).Adj
            ⟨.midPet k (if !b₀ then 1 else 0), by intro h; cases h⟩
            ⟨.midRail k (!b₀), by intro h; rcases LadderV.midRail.inj h with ⟨_, hb⟩; cases b₀ <;> simp at hb⟩ := by
          right; right; exact ⟨k, !b₀, Or.inr ⟨rfl, rfl⟩⟩
        have h3 : (H.induce ({LadderV.midRail k₀ b₀}ᶜ : Set _)).Reachable
            ⟨.midRail k (!b₀), by intro h; rcases LadderV.midRail.inj h with ⟨_, hb⟩; cases b₀ <;> simp at hb⟩
            ⟨.left (leftTerm hasK4 (!b₀)), hne_l0⟩ := by
          have heq : (⟨.midRail k (!b₀), by intro h; rcases LadderV.midRail.inj h with ⟨_, hb⟩; cases b₀ <;> simp at hb⟩ :
              {x : LadderV hasK4 r d // x ∈ ({LadderV.midRail k₀ b₀}ᶜ : Set _)}) =
              ⟨railV (k.val + 1) (by omega) (!b₀), by rw [hrailMid]; intro h; rcases LadderV.midRail.inj h with ⟨_, hb⟩; cases b₀ <;> simp at hb⟩ :=
            Subtype.ext (hrailMid k (!b₀)).symm
          rw [heq]; exact hrail_opp (k.val + 1) (by omega) _
        exact h1.trans (h2.reachable.trans h3)
    | rung j₀ b₀ =>
      -- Identical to midRail case: opposite rail !b₀ AND left AND right are completely intact!
      have hne_l0 : (LadderV.left (leftTerm hasK4 (!b₀)) : LadderV hasK4 r d) ≠ .rung j₀ b₀ := by intro h; cases h
      apply hconn_of_hub ⟨.left (leftTerm hasK4 (!b₀)), hne_l0⟩
      have hleft_all : ∀ (a : Fin (if hasK4 then 4 else 10))
          (ha : (LadderV.left a : LadderV hasK4 r d) ≠ .rung j₀ b₀),
          (H.induce ({LadderV.rung j₀ b₀}ᶜ : Set _)).Reachable ⟨.left a, ha⟩
            ⟨.left (leftTerm hasK4 (!b₀)), hne_l0⟩ :=
        fun a _ => hleft_intact (.rung j₀ b₀) (fun _ h => by cases h) a (leftTerm hasK4 (!b₀))
      have hrail_opp : ∀ (t : ℕ) (ht : t ≤ M_stage)
          (hneq : railV (hasK4 := hasK4) (r := r) (d := d) t ht (!b₀) ≠ .rung j₀ b₀),
          (H.induce ({LadderV.rung j₀ b₀}ᶜ : Set _)).Reachable ⟨railV t ht (!b₀), hneq⟩
            ⟨.left (leftTerm hasK4 (!b₀)), hne_l0⟩ := by
        intro t ht hneq
        have hav : ∀ s (hs : s ≤ M_stage), 0 ≤ s → s ≤ t →
            railV (hasK4 := hasK4) (r := r) (d := d) s hs (!b₀) ≠ .rung j₀ b₀ := by
          intro s hs _ _ heq
          rw [← hrailRung j₀ b₀] at heq
          have hb := (railV_inj heq).2; cases b₀ <;> simp at hb
        have h1 := (hrail_seg (.rung j₀ b₀) (!b₀) 0 t (by omega) ht (Nat.zero_le t) hav).symm
        have h2 : (H.induce ({LadderV.rung j₀ b₀}ᶜ : Set _)).Reachable
            ⟨railV 0 (by omega) (!b₀), hav 0 (by omega) le_rfl (Nat.zero_le t)⟩
            ⟨.left (leftTerm hasK4 (!b₀)), hne_l0⟩ := by
          have heq : (⟨railV 0 (by omega) (!b₀), hav 0 (by omega) le_rfl (Nat.zero_le t)⟩ :
              {x : LadderV hasK4 r d // x ∈ ({LadderV.rung j₀ b₀}ᶜ : Set _)}) =
              ⟨.left (leftTerm hasK4 (!b₀)), hne_l0⟩ := Subtype.ext (hrail0 (!b₀))
          rw [heq]
        exact h1.trans h2
      have hright_all : ∀ (a : Fin 10)
          (ha : (LadderV.right a : LadderV hasK4 r d) ≠ .rung j₀ b₀),
          (H.induce ({LadderV.rung j₀ b₀}ᶜ : Set _)).Reachable ⟨.right a, ha⟩
            ⟨.left (leftTerm hasK4 (!b₀)), hne_l0⟩ := by
        intro a _
        have h1 := hright_intact (.rung j₀ b₀) (fun _ h => by cases h) a (if !b₀ then 1 else 0)
        have h2 : (H.induce ({LadderV.rung j₀ b₀}ᶜ : Set _)).Reachable
            ⟨.right (if !b₀ then 1 else 0), by intro h; cases h⟩ ⟨.left (leftTerm hasK4 (!b₀)), hne_l0⟩ := by
          have heq : (⟨.right (if !b₀ then 1 else 0), by intro h; cases h⟩ :
              {x : LadderV hasK4 r d // x ∈ ({LadderV.rung j₀ b₀}ᶜ : Set _)}) =
              ⟨railV M_stage le_rfl (!b₀), by rw [hrailM]; intro h; cases h⟩ := Subtype.ext (hrailM (!b₀)).symm
          rw [heq]; exact hrail_opp M_stage le_rfl _
        exact h1.trans h2
      have hrail_same : ∀ (t : ℕ) (ht : t ≤ M_stage) (hne : t ≠ r + j₀.val + 1)
          (hneq : railV (hasK4 := hasK4) (r := r) (d := d) t ht b₀ ≠ .rung j₀ b₀),
          (H.induce ({LadderV.rung j₀ b₀}ᶜ : Set _)).Reachable ⟨railV t ht b₀, hneq⟩
            ⟨.left (leftTerm hasK4 (!b₀)), hne_l0⟩ := by
        intro t ht hne hneq
        by_cases hlt : t < r + j₀.val + 1
        · have hav : ∀ s (hs : s ≤ M_stage), 0 ≤ s → s ≤ t →
              railV (hasK4 := hasK4) (r := r) (d := d) s hs b₀ ≠ .rung j₀ b₀ := by
            intro s hs _ hs2 heq; rw [← hrailRung j₀ b₀] at heq; have := (railV_inj heq).1; omega
          have h1 := (hrail_seg (.rung j₀ b₀) b₀ 0 t (by omega) ht (Nat.zero_le t) hav).symm
          have h2 : (H.induce ({LadderV.rung j₀ b₀}ᶜ : Set _)).Reachable
              ⟨railV 0 (by omega) b₀, hav 0 (by omega) le_rfl (Nat.zero_le t)⟩
              ⟨.left (leftTerm hasK4 (!b₀)), hne_l0⟩ := by
            have heq : (⟨railV 0 (by omega) b₀, hav 0 (by omega) le_rfl (Nat.zero_le t)⟩ :
                {x : LadderV hasK4 r d // x ∈ ({LadderV.rung j₀ b₀}ᶜ : Set _)}) =
                ⟨.left (leftTerm hasK4 b₀), by intro h; cases h⟩ := Subtype.ext (hrail0 b₀)
            rw [heq]; exact hleft_all _ _
          exact h1.trans h2
        · have hgt : r + j₀.val + 1 < t := by omega
          have hav : ∀ s (hs : s ≤ M_stage), t ≤ s → s ≤ M_stage →
              railV (hasK4 := hasK4) (r := r) (d := d) s hs b₀ ≠ .rung j₀ b₀ := by
            intro s hs hs1 _ heq; rw [← hrailRung j₀ b₀] at heq; have := (railV_inj heq).1; omega
          have h1 := hrail_seg (.rung j₀ b₀) b₀ t M_stage ht le_rfl ht hav
          have h2 : (H.induce ({LadderV.rung j₀ b₀}ᶜ : Set _)).Reachable
              ⟨railV M_stage le_rfl b₀, hav M_stage le_rfl ht le_rfl⟩
              ⟨.left (leftTerm hasK4 (!b₀)), hne_l0⟩ := by
            have heq : (⟨railV M_stage le_rfl b₀, hav M_stage le_rfl ht le_rfl⟩ :
                {x : LadderV hasK4 r d // x ∈ ({LadderV.rung j₀ b₀}ᶜ : Set _)}) =
                ⟨.right (if b₀ then 1 else 0), by intro h; cases h⟩ := Subtype.ext (hrailM b₀)
            rw [heq]; exact hright_all _ _
          exact h1.trans h2
      rintro ⟨x, hx⟩
      cases x with
      | left a => exact hleft_all a hx
      | right a => exact hright_all a hx
      | midRail k b =>
        have heq : (⟨.midRail k b, hx⟩ : {x : LadderV hasK4 r d // x ∈ ({LadderV.rung j₀ b₀}ᶜ : Set _)}) =
            ⟨railV (k.val + 1) (by omega) b, by rw [hrailMid]; exact hx⟩ := Subtype.ext (hrailMid k b).symm
        rw [heq]
        by_cases hb : b = b₀
        · subst hb; exact hrail_same (k.val + 1) (by omega) (by omega) _
        · have hb' : b = !b₀ := by cases b <;> cases b₀ <;> first | rfl | exact absurd rfl hb
          subst hb'; exact hrail_opp (k.val + 1) (by omega) _
      | rung j b =>
        have heq : (⟨.rung j b, hx⟩ : {x : LadderV hasK4 r d // x ∈ ({LadderV.rung j₀ b₀}ᶜ : Set _)}) =
            ⟨railV (r + j.val + 1) (by omega) b, by rw [hrailRung]; exact hx⟩ := Subtype.ext (hrailRung j b).symm
        rw [heq]
        by_cases hb : b = b₀
        · subst hb
          have hj : r + j.val + 1 ≠ r + j₀.val + 1 := fun h => hx (by congr 1; apply Fin.ext; omega)
          exact hrail_same (r + j.val + 1) (by omega) hj _
        · have hb' : b = !b₀ := by cases b <;> cases b₀ <;> first | rfl | exact absurd rfl hb
          subst hb'; exact hrail_opp (r + j.val + 1) (by omega) _
      | midPet k a =>
        have h1 := hmid_intact (.rung j₀ b₀) k (fun _ h => by cases h) a (if !b₀ then 1 else 0)
        have h2 : (H.induce ({LadderV.rung j₀ b₀}ᶜ : Set _)).Adj
            ⟨.midPet k (if !b₀ then 1 else 0), by intro h; cases h⟩
            ⟨.midRail k (!b₀), by intro h; cases h⟩ := by
          right; right; exact ⟨k, !b₀, Or.inr ⟨rfl, rfl⟩⟩
        have h3 : (H.induce ({LadderV.rung j₀ b₀}ᶜ : Set _)).Reachable
            ⟨.midRail k (!b₀), by intro h; cases h⟩
            ⟨.left (leftTerm hasK4 (!b₀)), hne_l0⟩ := by
          have heq : (⟨.midRail k (!b₀), by intro h; cases h⟩ :
              {x : LadderV hasK4 r d // x ∈ ({LadderV.rung j₀ b₀}ᶜ : Set _)}) =
              ⟨railV (k.val + 1) (by omega) (!b₀), by rw [hrailMid]; intro h; cases h⟩ :=
            Subtype.ext (hrailMid k (!b₀)).symm
          rw [heq]; exact hrail_opp (k.val + 1) (by omega) _
        exact h1.trans (h2.reachable.trans h3)
  refine ⟨?_, hdel⟩
  -- H.Connected follows from hdel (.right 0) and hdel (.left (leftTerm hasK4 false))
  have : Nonempty (LadderV hasK4 r d) := ⟨.right 0⟩
  refine ⟨fun u v => ?_⟩
  let w0 : Fin 10 := if cR then 5 else 4
  have hw0_ne : (LadderV.right w0 : LadderV hasK4 r d) ≠ .right 0 := by
    dsimp [w0]; cases cR <;> intro h <;> cases h
  by_cases hu : u = .right 0
  · subst hu
    by_cases hv : v = .right 0
    · subst hv; exact Reachable.refl _
    · have hadj : H.Adj (.right 0) (.right w0) :=
        Or.inl (Or.inr (Or.inr ⟨0, w0, rfl, rfl, by dsimp [w0]; cases cR <;> decide⟩))
      obtain ⟨w⟩ := (hdel (.right 0)).preconnected ⟨.right w0, hw0_ne⟩ ⟨v, hv⟩
      exact hadj.reachable.trans ⟨w.map (SimpleGraph.Embedding.induce _).toHom⟩
  · by_cases hv : v = .right 0
    · subst hv
      have hadj : H.Adj (.right w0) (.right 0) :=
        Or.inl (Or.inr (Or.inr ⟨w0, 0, rfl, rfl, by dsimp [w0]; cases cR <;> decide⟩))
      obtain ⟨w⟩ := (hdel (.right 0)).preconnected ⟨u, hu⟩ ⟨.right w0, hw0_ne⟩
      exact Reachable.trans ⟨w.map (SimpleGraph.Embedding.induce _).toHom⟩ hadj.reachable
    · obtain ⟨w⟩ := (hdel (.right 0)).preconnected ⟨u, hu⟩ ⟨v, hv⟩
      exact ⟨w.map (SimpleGraph.Embedding.induce _).toHom⟩


private lemma graphKConnected_two_of_map {n : ℕ} {V : Type} [Fintype V] (e : V ≃ Fin n)
    (H : SimpleGraph V) (hn : 2 < n)
    (hH : H.Connected ∧ ∀ z : V, (H.induce ({z}ᶜ : Set V)).Connected) :
    graphKConnected (H.map e.toEmbedding) 2 := by
  rw [graphKConnected_two_iff]
  refine ⟨hn, ?_, ?_⟩
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨w⟩ := hH.1.preconnected (e.symm x) (e.symm y)
    let φ : H →g H.map e.toEmbedding :=
      ⟨e, fun hab => by change (H.map e.toEmbedding).Adj _ _; rw [SimpleGraph.map_adj]; exact ⟨_, _, hab, rfl, rfl⟩⟩
    have hr : (H.map e.toEmbedding).Reachable (e (e.symm x)) (e (e.symm y)) := ⟨w.map φ⟩
    simpa using hr
  · intro x
    have hconn := hH.2 (e.symm x)
    have : Nonempty {y : Fin n // y ∈ ({x}ᶜ : Set (Fin n))} := by
      obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
      exact ⟨⟨e v, fun h => hv (by simpa using congrArg e.symm h)⟩⟩
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
    have ha' : e.symm a ∈ ({e.symm x}ᶜ : Set V) := fun h => ha (by simpa using congrArg e h)
    have hb' : e.symm b ∈ ({e.symm x}ᶜ : Set V) := fun h => hb (by simpa using congrArg e h)
    obtain ⟨w⟩ := hconn.preconnected ⟨e.symm a, ha'⟩ ⟨e.symm b, hb'⟩
    let φ : H.induce ({e.symm x}ᶜ : Set V) →g (H.map e.toEmbedding).induce ({x}ᶜ : Set (Fin n)) :=
      ⟨fun p => ⟨e p.1, fun h => p.2 (by simpa using congrArg e.symm h)⟩,
       fun hab => by change (H.map e.toEmbedding).Adj _ _; rw [SimpleGraph.map_adj]; exact ⟨_, _, hab, rfl, rfl⟩⟩
    have hr : ((H.map e.toEmbedding).induce ({x}ᶜ : Set (Fin n))).Reachable
        (φ ⟨e.symm a, ha'⟩) (φ ⟨e.symm b, hb'⟩) := ⟨w.map φ⟩
    have h1 : φ ⟨e.symm a, ha'⟩ = ⟨a, ha⟩ := Subtype.ext (e.apply_symm_apply a)
    have h2 : φ ⟨e.symm b, hb'⟩ = ⟨b, hb⟩ := Subtype.ext (e.apply_symm_apply b)
    rw [h1, h2] at hr
    exact hr

private def ladderLeftMatch (hasK4 : Bool) (r : ℕ) (d : Fin 3) (cL : Bool) :
    Finset (Sym2 (LadderV hasK4 r d)) :=
  match hasK4 with
  | true => (mK cL).image (Sym2.map LadderV.left)
  | false => (mP cL).image (Sym2.map LadderV.left)

private def ladderMidMatch (hasK4 : Bool) (r : ℕ) (d : Fin 3) (cM : Fin r → Bool) :
    Finset (Sym2 (LadderV hasK4 r d)) :=
  Finset.univ.biUnion fun k : Fin r => (mP (cM k)).image (Sym2.map (LadderV.midPet k))

private def ladderRightMatch (hasK4 : Bool) (r : ℕ) (d : Fin 3) (cR : Bool) :
    Finset (Sym2 (LadderV hasK4 r d)) :=
  (mP cR).image (Sym2.map LadderV.right)

private def ladderRung1Match (hasK4 : Bool) (r : ℕ) (d : Fin 3) (withRung1 : Bool) :
    Finset (Sym2 (LadderV hasK4 r d)) :=
  if h : d.val = 2 ∧ withRung1 = true then
    {s(LadderV.rung ⟨1, by omega⟩ false, LadderV.rung ⟨1, by omega⟩ true)}
  else ∅

private def ladderMatchV (hasK4 : Bool) (r : ℕ) (d : Fin 3)
    (cL : Bool) (cM : Fin r → Bool) (cR : Bool) (withRung1 : Bool) :
    Finset (Sym2 (LadderV hasK4 r d)) :=
  ladderLeftMatch hasK4 r d cL ∪ ladderMidMatch hasK4 r d cM ∪
    ladderRightMatch hasK4 r d cR ∪ ladderRung1Match hasK4 r d withRung1

private lemma ladderLeftMatch_mem {hasK4 : Bool} {r : ℕ} {d : Fin 3} {cL : Bool}
    {x : Sym2 (LadderV hasK4 r d)} (hx : x ∈ ladderLeftMatch hasK4 r d cL) :
    ∀ v ∈ x, ∃ a, v = LadderV.left a := by
  intro v hv
  cases hasK4 with
  | true =>
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
    rcases Sym2.mem_map.mp hv with ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩
  | false =>
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
    rcases Sym2.mem_map.mp hv with ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩

private lemma ladderMidMatch_mem {hasK4 : Bool} {r : ℕ} {d : Fin 3} {cM : Fin r → Bool}
    {x : Sym2 (LadderV hasK4 r d)} (hx : x ∈ ladderMidMatch hasK4 r d cM) :
    ∃ k : Fin r, ∀ v ∈ x, ∃ a, v = LadderV.midPet k a := by
  rcases Finset.mem_biUnion.mp hx with ⟨k, _, hk⟩
  refine ⟨k, fun v hv => ?_⟩
  rcases Finset.mem_image.mp hk with ⟨y, _, rfl⟩
  rcases Sym2.mem_map.mp hv with ⟨a, _, rfl⟩
  exact ⟨a, rfl⟩

private lemma ladderRightMatch_mem {hasK4 : Bool} {r : ℕ} {d : Fin 3} {cR : Bool}
    {x : Sym2 (LadderV hasK4 r d)} (hx : x ∈ ladderRightMatch hasK4 r d cR) :
    ∀ v ∈ x, ∃ a, v = LadderV.right a := by
  intro v hv
  rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
  rcases Sym2.mem_map.mp hv with ⟨a, _, rfl⟩
  exact ⟨a, rfl⟩

private lemma ladderRung1Match_mem {hasK4 : Bool} {r : ℕ} {d : Fin 3} {withRung1 : Bool}
    {x : Sym2 (LadderV hasK4 r d)} (hx : x ∈ ladderRung1Match hasK4 r d withRung1) :
    ∀ v ∈ x, ∃ j b, v = LadderV.rung j b := by
  unfold ladderRung1Match at hx
  split_ifs at hx with h
  · rw [Finset.mem_singleton] at hx; subst hx
    intro v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
  · simp at hx

private lemma ladderMatchV_card (hasK4 : Bool) (r : ℕ) (d : Fin 3)
    (cL : Bool) (cM : Fin r → Bool) (cR : Bool) (withRung1 : Bool) :
    (ladderMatchV hasK4 r d cL cM cR withRung1).card =
      (if hasK4 then 2 else 4) + 4 * r + 4 + (if d.val = 2 ∧ withRung1 = true then 1 else 0) := by
  unfold ladderMatchV
  have hdisj1 : Disjoint (ladderLeftMatch hasK4 r d cL) (ladderMidMatch hasK4 r d cM) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨k, hk⟩ := ladderMidMatch_mem h2
    induction x using Sym2.ind with
    | _ u v =>
      obtain ⟨_, hu1⟩ := ladderLeftMatch_mem h1 u (by simp)
      obtain ⟨_, hu2⟩ := hk u (by simp)
      rw [hu1] at hu2; cases hu2
  have hdisj2 : Disjoint (ladderLeftMatch hasK4 r d cL ∪ ladderMidMatch hasK4 r d cM)
      (ladderRightMatch hasK4 r d cR) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    induction x using Sym2.ind with
    | _ u v =>
      obtain ⟨_, hu2⟩ := ladderRightMatch_mem h2 u (by simp)
      rcases Finset.mem_union.mp h1 with hL | hM
      · obtain ⟨_, hu1⟩ := ladderLeftMatch_mem hL u (by simp); rw [hu1] at hu2; cases hu2
      · obtain ⟨_, hk⟩ := ladderMidMatch_mem hM
        obtain ⟨_, hu1⟩ := hk u (by simp); rw [hu1] at hu2; cases hu2
  have hdisj3 : Disjoint (ladderLeftMatch hasK4 r d cL ∪ ladderMidMatch hasK4 r d cM ∪
      ladderRightMatch hasK4 r d cR) (ladderRung1Match hasK4 r d withRung1) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    induction x using Sym2.ind with
    | _ u v =>
      obtain ⟨_, _, hu2⟩ := ladderRung1Match_mem h2 u (by simp)
      rcases Finset.mem_union.mp h1 with hLM | hR
      · rcases Finset.mem_union.mp hLM with hL | hM
        · obtain ⟨_, hu1⟩ := ladderLeftMatch_mem hL u (by simp); rw [hu1] at hu2; cases hu2
        · obtain ⟨_, hk⟩ := ladderMidMatch_mem hM
          obtain ⟨_, hu1⟩ := hk u (by simp); rw [hu1] at hu2; cases hu2
      · obtain ⟨_, hu1⟩ := ladderRightMatch_mem hR u (by simp); rw [hu1] at hu2; cases hu2
  rw [Finset.card_union_of_disjoint hdisj3, Finset.card_union_of_disjoint hdisj2,
      Finset.card_union_of_disjoint hdisj1]
  have hL : (ladderLeftMatch hasK4 r d cL).card = if hasK4 then 2 else 4 := by
    cases hasK4
    · simp only [ladderLeftMatch, Bool.false_eq_true, ↓reduceIte]
      have hinj : Function.Injective (LadderV.left (hasK4 := false) (r := r) (d := d)) :=
        fun _ _ h => LadderV.left.inj h
      rw [Finset.card_image_of_injective _ (Sym2.map.injective hinj)]
      exact mP_card cL
    · simp only [ladderLeftMatch, ↓reduceIte]
      have hinj : Function.Injective (LadderV.left (hasK4 := true) (r := r) (d := d)) :=
        fun _ _ h => LadderV.left.inj h
      rw [Finset.card_image_of_injective _ (Sym2.map.injective hinj)]
      exact mK_card cL
  have hM : (ladderMidMatch hasK4 r d cM).card = 4 * r := by
    unfold ladderMidMatch
    rw [Finset.card_biUnion]
    · have hterm : ∀ k : Fin r,
          ((mP (cM k)).image (Sym2.map (LadderV.midPet (hasK4 := hasK4) (r := r) (d := d) k))).card = 4 := by
        intro k
        have hinj : Function.Injective (LadderV.midPet (hasK4 := hasK4) (r := r) (d := d) k) :=
          fun _ _ h => (LadderV.midPet.inj h).2
        rw [Finset.card_image_of_injective _ (Sym2.map.injective hinj)]
        exact mP_card (cM k)
      simp [hterm, mul_comm]
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨y₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨y₂, _, heq⟩
      induction y₁ using Sym2.ind with
      | _ a₁ b₁ =>
        have hmem : LadderV.midPet (hasK4 := hasK4) (r := r) (d := d) k₁ a₁ ∈ Sym2.map (LadderV.midPet (hasK4 := hasK4) (r := r) (d := d) k₂) y₂ := by
          rw [heq]; simp
        rcases Sym2.mem_map.mp hmem with ⟨a₂, _, ha⟩
        exact hne (LadderV.midPet.inj ha).1.symm
  have hR : (ladderRightMatch hasK4 r d cR).card = 4 := by
    unfold ladderRightMatch
    have hinj : Function.Injective (LadderV.right (hasK4 := hasK4) (r := r) (d := d)) :=
      fun _ _ h => LadderV.right.inj h
    rw [Finset.card_image_of_injective _ (Sym2.map.injective hinj)]
    exact mP_card cR
  have hG : (ladderRung1Match hasK4 r d withRung1).card = if d.val = 2 ∧ withRung1 = true then 1 else 0 := by
    unfold ladderRung1Match
    split_ifs <;> simp
  rw [hL, hM, hR, hG]

private lemma ladderRemGraph_le_deleteEdges (hasK4 : Bool) (r : ℕ) (d : Fin 3)
    (cL : Bool) (cM : Fin r → Bool) (cR : Bool) (withRung1 : Bool) :
    ladderRemGraph hasK4 r d cL cM cR ≤
      (ladderGraph hasK4 r d).deleteEdges (ladderMatchV hasK4 r d cL cM cR withRung1 : Set _) := by
  intro u v huv
  rw [SimpleGraph.deleteEdges_adj]
  rcases huv with (⟨a, b, rfl, rfl, hab⟩ | ⟨k, a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩) |
      hrail | hattach
  · refine ⟨Or.inl (Or.inl ⟨a, b, rfl, rfl, ?_⟩), ?_⟩
    · cases hasK4
      · exact (SimpleGraph.deleteEdges_adj.mp (petGadRem_le cL hab)).1
      · exact (SimpleGraph.deleteEdges_adj.mp (k4GadRem_le cL hab)).1
    · intro hmem
      change s(LadderV.left a, LadderV.left b) ∈ ladderMatchV hasK4 r d cL cM cR withRung1 at hmem
      unfold ladderMatchV at hmem
      rcases Finset.mem_union.mp hmem with h1 | hRung
      · rcases Finset.mem_union.mp h1 with h2 | hRight
        · rcases Finset.mem_union.mp h2 with hLeft | hMid
          · cases hasK4
            · rcases Finset.mem_image.mp hLeft with ⟨y, hy, hyEq⟩
              have hinj : Function.Injective (LadderV.left (hasK4 := false) (r := r) (d := d)) :=
                fun _ _ h => LadderV.left.inj h
              have : y = s(a, b) := Sym2.map.injective hinj (by simpa using hyEq)
              subst this
              exact (SimpleGraph.deleteEdges_adj.mp (petGadRem_le cL hab)).2 hy
            · rcases Finset.mem_image.mp hLeft with ⟨y, hy, hyEq⟩
              have hinj : Function.Injective (LadderV.left (hasK4 := true) (r := r) (d := d)) :=
                fun _ _ h => LadderV.left.inj h
              have : y = s(a, b) := Sym2.map.injective hinj (by simpa using hyEq)
              subst this
              exact (SimpleGraph.deleteEdges_adj.mp (k4GadRem_le cL hab)).2 hy
          · obtain ⟨_, hk⟩ := ladderMidMatch_mem hMid
            obtain ⟨_, hu⟩ := hk (.left a) (by simp); cases hu
        · obtain ⟨_, hu⟩ := ladderRightMatch_mem hRight (.left a) (by simp); cases hu
      · obtain ⟨_, _, hu⟩ := ladderRung1Match_mem hRung (.left a) (by simp); cases hu
  · refine ⟨Or.inl (Or.inr (Or.inl ⟨k, a, b, rfl, rfl, (SimpleGraph.deleteEdges_adj.mp (petGadRem_le (cM k) hab)).1⟩)), ?_⟩
    intro hmem
    change s(LadderV.midPet k a, LadderV.midPet k b) ∈ ladderMatchV hasK4 r d cL cM cR withRung1 at hmem
    unfold ladderMatchV at hmem
    rcases Finset.mem_union.mp hmem with h1 | hRung
    · rcases Finset.mem_union.mp h1 with h2 | hRight
      · rcases Finset.mem_union.mp h2 with hLeft | hMid
        · obtain ⟨_, hu⟩ := ladderLeftMatch_mem hLeft (.midPet k a) (by simp); cases hu
        · rcases Finset.mem_biUnion.mp hMid with ⟨k', _, hk'⟩
          rcases Finset.mem_image.mp hk' with ⟨y, hy, hyEq⟩
          have hmem' : LadderV.midPet (hasK4 := hasK4) (r := r) (d := d) k a ∈ Sym2.map (LadderV.midPet (hasK4 := hasK4) (r := r) (d := d) k') y := by rw [hyEq]; simp
          rcases Sym2.mem_map.mp hmem' with ⟨_, _, ha⟩
          have hkEq : k' = k := (LadderV.midPet.inj ha).1
          subst hkEq
          have hinj : Function.Injective (LadderV.midPet (hasK4 := hasK4) (r := r) (d := d) k') :=
            fun _ _ h => (LadderV.midPet.inj h).2
          have : y = s(a, b) := Sym2.map.injective hinj (by simpa using hyEq)
          subst this
          exact (SimpleGraph.deleteEdges_adj.mp (petGadRem_le (cM k') hab)).2 hy
      · obtain ⟨_, hu⟩ := ladderRightMatch_mem hRight (.midPet k a) (by simp); cases hu
    · obtain ⟨_, _, hu⟩ := ladderRung1Match_mem hRung (.midPet k a) (by simp); cases hu
  · refine ⟨Or.inl (Or.inr (Or.inr ⟨a, b, rfl, rfl, (SimpleGraph.deleteEdges_adj.mp (petGadRem_le cR hab)).1⟩)), ?_⟩
    intro hmem
    change s(LadderV.right a, LadderV.right b) ∈ ladderMatchV hasK4 r d cL cM cR withRung1 at hmem
    unfold ladderMatchV at hmem
    rcases Finset.mem_union.mp hmem with h1 | hRung
    · rcases Finset.mem_union.mp h1 with h2 | hRight
      · rcases Finset.mem_union.mp h2 with hLeft | hMid
        · obtain ⟨_, hu⟩ := ladderLeftMatch_mem hLeft (.right a) (by simp); cases hu
        · obtain ⟨_, hk⟩ := ladderMidMatch_mem hMid
          obtain ⟨_, hu⟩ := hk (.right a) (by simp); cases hu
      · rcases Finset.mem_image.mp hRight with ⟨y, hy, hyEq⟩
        have hinj : Function.Injective (LadderV.right (hasK4 := hasK4) (r := r) (d := d)) :=
          fun _ _ h => LadderV.right.inj h
        have : y = s(a, b) := Sym2.map.injective hinj (by simpa using hyEq)
        subst this
        exact (SimpleGraph.deleteEdges_adj.mp (petGadRem_le cR hab)).2 hy
    · obtain ⟨_, _, hu⟩ := ladderRung1Match_mem hRung (.right a) (by simp); cases hu
  · refine ⟨Or.inr (Or.inl hrail), ?_⟩
    intro hmem
    change s(u, v) ∈ ladderMatchV hasK4 r d cL cM cR withRung1 at hmem
    have hst : stageOf u ≠ stageOf v := by
      rcases hrail with ⟨t, ht, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> rw [stageOf_railV, stageOf_railV] <;> omega
    unfold ladderMatchV at hmem
    rcases Finset.mem_union.mp hmem with h1 | hRung
    · rcases Finset.mem_union.mp h1 with h2 | hRight
      · rcases Finset.mem_union.mp h2 with hLeft | hMid
        · obtain ⟨_, hu1⟩ := ladderLeftMatch_mem hLeft u (by simp)
          obtain ⟨_, hv1⟩ := ladderLeftMatch_mem hLeft v (by simp)
          rw [hu1, hv1] at hst; exact hst rfl
        · obtain ⟨k, hk⟩ := ladderMidMatch_mem hMid
          obtain ⟨_, hu1⟩ := hk u (by simp); obtain ⟨_, hv1⟩ := hk v (by simp)
          rw [hu1, hv1] at hst; exact hst rfl
      · obtain ⟨_, hu1⟩ := ladderRightMatch_mem hRight u (by simp)
        obtain ⟨_, hv1⟩ := ladderRightMatch_mem hRight v (by simp)
        rw [hu1, hv1] at hst; exact hst rfl
    · unfold ladderRung1Match at hRung
      split_ifs at hRung with h
      · rw [Finset.mem_singleton] at hRung
        rcases Sym2.eq_iff.mp hRung with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hst rfl
      · simp at hRung
  · refine ⟨Or.inr (Or.inr (Or.inl hattach)), ?_⟩
    intro hmem
    change s(u, v) ∈ ladderMatchV hasK4 r d cL cM cR withRung1 at hmem
    have hmidRail : ∃ k b, LadderV.midRail k b ∈ s(u, v) := by
      rcases hattach with ⟨k, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨k, b, by simp⟩
      · exact ⟨k, b, by simp⟩
    obtain ⟨k, b, hm⟩ := hmidRail
    unfold ladderMatchV at hmem
    rcases Finset.mem_union.mp hmem with h1 | hRung
    · rcases Finset.mem_union.mp h1 with h2 | hRight
      · rcases Finset.mem_union.mp h2 with hLeft | hMid
        · obtain ⟨_, h⟩ := ladderLeftMatch_mem hLeft _ hm; cases h
        · obtain ⟨_, hk⟩ := ladderMidMatch_mem hMid
          obtain ⟨_, h⟩ := hk _ hm; cases h
      · obtain ⟨_, h⟩ := ladderRightMatch_mem hRight _ hm; cases h
    · obtain ⟨_, _, h⟩ := ladderRung1Match_mem hRung _ hm; cases h

private lemma ladderMatch_graphMatching {n : ℕ} (hasK4 : Bool) (r : ℕ) (d : Fin 3)
    (e : LadderV hasK4 r d ≃ Fin n)
    (cL : Bool) (cM : Fin r → Bool) (cR : Bool) (withRung1 : Bool) :
    graphMatching ((ladderGraph hasK4 r d).map e.toEmbedding)
      ((ladderMatchV hasK4 r d cL cM cR withRung1).image (Sym2.map e)) := by
  let M_V := ladderMatchV hasK4 r d cL cM cR withRung1
  have hsub : ∀ x ∈ M_V, x ∈ (ladderGraph hasK4 r d).edgeSet := by
    intro x hx
    unfold M_V ladderMatchV at hx
    rcases Finset.mem_union.mp hx with h1 | hRung
    · rcases Finset.mem_union.mp h1 with h2 | hRight
      · rcases Finset.mem_union.mp h2 with hLeft | hMid
        · cases hasK4
          · rcases Finset.mem_image.mp hLeft with ⟨y, hy, rfl⟩
            induction y using Sym2.ind with
            | _ a b => exact Or.inl (Or.inl ⟨a, b, rfl, rfl, (mP_matching cL).1 hy⟩)
          · rcases Finset.mem_image.mp hLeft with ⟨y, hy, rfl⟩
            induction y using Sym2.ind with
            | _ a b => exact Or.inl (Or.inl ⟨a, b, rfl, rfl, (mK_matching cL).1 hy⟩)
        · rcases Finset.mem_biUnion.mp hMid with ⟨k, _, hk⟩
          rcases Finset.mem_image.mp hk with ⟨y, hy, rfl⟩
          induction y using Sym2.ind with
          | _ a b => exact Or.inl (Or.inr (Or.inl ⟨k, a, b, rfl, rfl, (mP_matching (cM k)).1 hy⟩))
      · rcases Finset.mem_image.mp hRight with ⟨y, hy, rfl⟩
        induction y using Sym2.ind with
        | _ a b => exact Or.inl (Or.inr (Or.inr ⟨a, b, rfl, rfl, (mP_matching cR).1 hy⟩))
    · unfold ladderRung1Match at hRung
      split_ifs at hRung with h
      · rw [Finset.mem_singleton] at hRung; subst hRung
        exact Or.inr (Or.inr (Or.inr ⟨⟨1, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩))
      · simp at hRung
  have hdisjV : ∀ x₁ ∈ M_V, ∀ x₂ ∈ M_V, ∀ v : LadderV hasK4 r d, v ∈ x₁ → v ∈ x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ v hv₁ hv₂
    unfold M_V ladderMatchV at hx₁ hx₂
    rcases Finset.mem_union.mp hx₁ with h1 | hR1
    · rcases Finset.mem_union.mp h1 with h2 | hRi1
      · rcases Finset.mem_union.mp h2 with hL1 | hM1
        · obtain ⟨a, rfl⟩ := ladderLeftMatch_mem hL1 v hv₁
          rcases Finset.mem_union.mp hx₂ with h1' | hR2
          · rcases Finset.mem_union.mp h1' with h2' | hRi2
            · rcases Finset.mem_union.mp h2' with hL2 | hM2
              · cases hasK4
                · rcases Finset.mem_image.mp hL1 with ⟨y₁, hy₁, rfl⟩
                  rcases Finset.mem_image.mp hL2 with ⟨y₂, hy₂, rfl⟩
                  rcases Sym2.mem_map.mp hv₁ with ⟨a₁, ha₁, h1eq⟩
                  rcases Sym2.mem_map.mp hv₂ with ⟨a₂, ha₂, h2eq⟩
                  rw [LadderV.left.inj h1eq] at ha₁
                  rw [LadderV.left.inj h2eq] at ha₂
                  exact congrArg _ ((mP_matching cL).2 y₁ hy₁ y₂ hy₂ a ha₁ ha₂)
                · rcases Finset.mem_image.mp hL1 with ⟨y₁, hy₁, rfl⟩
                  rcases Finset.mem_image.mp hL2 with ⟨y₂, hy₂, rfl⟩
                  rcases Sym2.mem_map.mp hv₁ with ⟨a₁, ha₁, h1eq⟩
                  rcases Sym2.mem_map.mp hv₂ with ⟨a₂, ha₂, h2eq⟩
                  rw [LadderV.left.inj h1eq] at ha₁
                  rw [LadderV.left.inj h2eq] at ha₂
                  exact congrArg _ ((mK_matching cL).2 y₁ hy₁ y₂ hy₂ a ha₁ ha₂)
              · obtain ⟨_, hk⟩ := ladderMidMatch_mem hM2
                obtain ⟨_, h⟩ := hk _ hv₂; cases h
            · obtain ⟨_, h⟩ := ladderRightMatch_mem hRi2 _ hv₂; cases h
          · obtain ⟨_, _, h⟩ := ladderRung1Match_mem hR2 _ hv₂; cases h
        · obtain ⟨k₁, hk₁⟩ := ladderMidMatch_mem hM1
          obtain ⟨a, rfl⟩ := hk₁ v hv₁
          rcases Finset.mem_union.mp hx₂ with h1' | hR2
          · rcases Finset.mem_union.mp h1' with h2' | hRi2
            · rcases Finset.mem_union.mp h2' with hL2 | hM2
              · obtain ⟨_, h⟩ := ladderLeftMatch_mem hL2 _ hv₂; cases h
              · rcases Finset.mem_biUnion.mp hM1 with ⟨k1', _, h1k⟩
                rcases Finset.mem_biUnion.mp hM2 with ⟨k2', _, h2k⟩
                rcases Finset.mem_image.mp h1k with ⟨y₁, hy₁, rfl⟩
                rcases Finset.mem_image.mp h2k with ⟨y₂, hy₂, rfl⟩
                rcases Sym2.mem_map.mp hv₁ with ⟨a₁, ha₁, h1eq⟩
                rcases Sym2.mem_map.mp hv₂ with ⟨a₂, ha₂, h2eq⟩
                have hk1 : k1' = k₁ := (LadderV.midPet.inj h1eq).1
                have hk2 : k2' = k₁ := (LadderV.midPet.inj h2eq).1
                have ha1 : a₁ = a := (LadderV.midPet.inj h1eq).2
                have ha2 : a₂ = a := (LadderV.midPet.inj h2eq).2
                subst hk1; subst hk2; rw [ha1] at ha₁; rw [ha2] at ha₂
                exact congrArg _ ((mP_matching (cM k2')).2 y₁ hy₁ y₂ hy₂ a ha₁ ha₂)
            · obtain ⟨_, h⟩ := ladderRightMatch_mem hRi2 _ hv₂; cases h
          · obtain ⟨_, _, h⟩ := ladderRung1Match_mem hR2 _ hv₂; cases h
      · obtain ⟨a, rfl⟩ := ladderRightMatch_mem hRi1 v hv₁
        rcases Finset.mem_union.mp hx₂ with h1' | hR2
        · rcases Finset.mem_union.mp h1' with h2' | hRi2
          · rcases Finset.mem_union.mp h2' with hL2 | hM2
            · obtain ⟨_, h⟩ := ladderLeftMatch_mem hL2 _ hv₂; cases h
            · obtain ⟨_, hk⟩ := ladderMidMatch_mem hM2
              obtain ⟨_, h⟩ := hk _ hv₂; cases h
          · rcases Finset.mem_image.mp hRi1 with ⟨y₁, hy₁, rfl⟩
            rcases Finset.mem_image.mp hRi2 with ⟨y₂, hy₂, rfl⟩
            rcases Sym2.mem_map.mp hv₁ with ⟨a₁, ha₁, h1eq⟩
            rcases Sym2.mem_map.mp hv₂ with ⟨a₂, ha₂, h2eq⟩
            rw [LadderV.right.inj h1eq] at ha₁
            rw [LadderV.right.inj h2eq] at ha₂
            exact congrArg _ ((mP_matching cR).2 y₁ hy₁ y₂ hy₂ a ha₁ ha₂)
        · obtain ⟨_, _, h⟩ := ladderRung1Match_mem hR2 _ hv₂; cases h
    · obtain ⟨j, b, rfl⟩ := ladderRung1Match_mem hR1 v hv₁
      rcases Finset.mem_union.mp hx₂ with h1' | hR2
      · rcases Finset.mem_union.mp h1' with h2' | hRi2
        · rcases Finset.mem_union.mp h2' with hL2 | hM2
          · obtain ⟨_, h⟩ := ladderLeftMatch_mem hL2 _ hv₂; cases h
          · obtain ⟨_, hk⟩ := ladderMidMatch_mem hM2
            obtain ⟨_, h⟩ := hk _ hv₂; cases h
        · obtain ⟨_, h⟩ := ladderRightMatch_mem hRi2 _ hv₂; cases h
      · unfold ladderRung1Match at hR1 hR2
        split_ifs at hR1 hR2 with h
        · rw [Finset.mem_singleton] at hR1 hR2; rw [hR1, hR2]
        · simp at hR1
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    have hyE := hsub y hy
    induction y using Sym2.ind with
    | _ u v =>
      change ((ladderGraph hasK4 r d).map e.toEmbedding).Adj (e u) (e v)
      rw [SimpleGraph.map_adj]; exact ⟨u, v, hyE, rfl, rfl⟩
  · intro x₁ hx₁ x₂ hx₂ v hv₁ hv₂
    rcases Finset.mem_image.mp hx₁ with ⟨y₁, hy₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨y₂, hy₂, rfl⟩
    rcases Sym2.mem_map.mp hv₁ with ⟨v₁, hv₁', h1eq⟩
    rcases Sym2.mem_map.mp hv₂ with ⟨v₂, hv₂', h2eq⟩
    have hvEq : v₁ = v₂ := e.injective (h1eq.trans h2eq.symm)
    subst hvEq
    rw [hdisjV y₁ hy₁ y₂ hy₂ v₁ hv₁' hv₂']

private lemma ladder_upper_bound {n : ℕ} (hasK4 : Bool) (r : ℕ) (d : Fin 3)
    (e : LadderV hasK4 r d ≃ Fin n)
    {M' : Finset (Sym2 (Fin n))}
    (hrem : graphRemovable ((ladderGraph hasK4 r d).map e.toEmbedding) 2 M')
    (hf : ∀ (hd : 1 ≤ d.val),
      s(e (.rung ⟨0, hd⟩ false), e (.rung ⟨0, hd⟩ true)) ∉ M') :
    M'.card ≤ (if hasK4 then 2 else 4) + 4 * r + 4 + (if d.val = 2 then 1 else 0) := by
  classical
  let G := (ladderGraph hasK4 r d).map e.toEmbedding
  have hG_adj : ∀ u v : Fin n, G.Adj u v ↔ (ladderGraph hasK4 r d).Adj (e.symm u) (e.symm v) := by
    intro u v
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      have ha' : e.symm u = a := by rw [← ha]; exact e.symm_apply_apply a
      have hb' : e.symm v = b := by rw [← hb]; exact e.symm_apply_apply b
      rw [ha', hb']; exact hab
    · intro hab
      exact ⟨e.symm u, e.symm v, hab, e.apply_symm_apply u, e.apply_symm_apply v⟩
  -- 1. No rail edge is in M'
  have hno_rail : ∀ (t : ℕ) (ht : t + 1 ≤ r + d.val + 1) (b : Bool),
      s(e (railV (hasK4 := hasK4) (r := r) (d := d) t (by omega) b),
        e (railV (hasK4 := hasK4) (r := r) (d := d) (t + 1) ht b)) ∉ M' := by
    intro t ht b
    let A : Finset (Fin n) := Finset.univ.filter fun x => stageOf (e.symm x) ≤ t
    have hA_card : 2 ≤ A.card := by
      have h0 : e (.left (leftTerm hasK4 false)) ∈ A :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [stageOf]⟩
      have h1 : e (.left (leftTerm hasK4 true)) ∈ A :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [stageOf]⟩
      have hne : e (.left (leftTerm hasK4 false)) ≠ e (.left (leftTerm hasK4 true)) := by
        intro h; have := LadderV.left.inj (e.injective h)
        cases hasK4 <;> simp [leftTerm] at this
      have hsub : ({e (.left (leftTerm hasK4 false)), e (.left (leftTerm hasK4 true))} : Finset (Fin n)) ⊆ A := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at this; exact this
    have hAc_card : 1 ≤ (Finset.univ \ A).card := by
      have hr0 : e (.right 0) ∈ Finset.univ \ A :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
          have hst := (Finset.mem_filter.mp h).2; simp [stageOf] at hst; omega⟩
      exact Finset.card_pos.mpr ⟨_, hr0⟩
    have ha2 : e (railV (hasK4 := hasK4) (r := r) (d := d) t (by omega) (!b)) ∈ A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [stageOf_railV]⟩
    refine not_mem_removable_of_two_edge_cut hrem A hA_card hAc_card
      (e (railV t (by omega) b)) (e (railV t (by omega) (!b)))
      (e (railV (t + 1) ht b)) (e (railV (t + 1) ht (!b))) ha2 ?_
    intro u v huv hu hv
    rw [hG_adj] at huv
    have hu_st : stageOf (e.symm u) ≤ t := (Finset.mem_filter.mp hu).2
    have hv_st : ¬ stageOf (e.symm v) ≤ t := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    rcases huv with (⟨a, b', hu', hv', _⟩ | ⟨k, a, b', hu', hv', _⟩ | ⟨a, b', hu', hv', _⟩) |
        ⟨t', ht', b', ⟨hu', hv'⟩ | ⟨hv', hu'⟩⟩ | ⟨k, b', ⟨hu', hv'⟩ | ⟨hv', hu'⟩⟩ |
        ⟨j, ⟨hu', hv'⟩ | ⟨hu', hv'⟩⟩
    · rw [hu'] at hu_st; rw [hv'] at hv_st; simp [stageOf] at hu_st hv_st
    · rw [hu'] at hu_st; rw [hv'] at hv_st; simp [stageOf] at hu_st hv_st; omega
    · rw [hu'] at hu_st; rw [hv'] at hv_st; simp [stageOf] at hu_st hv_st; omega
    · rw [hu'] at hu_st; rw [hv'] at hv_st; rw [stageOf_railV] at hu_st hv_st
      have htEq : t' = t := by omega
      subst htEq
      have huE : u = e (railV t' (by omega) b') := by rw [← hu', e.apply_symm_apply]
      have hvE : v = e (railV (t' + 1) ht' b') := by rw [← hv', e.apply_symm_apply]
      rw [huE, hvE]
      by_cases hb : b' = b
      · subst hb; left; rfl
      · have hb' : b' = !b := by cases b' <;> cases b <;> first | rfl | exact absurd rfl hb
        subst hb'; right; rfl
    · rw [hu'] at hu_st; rw [hv'] at hv_st; rw [stageOf_railV] at hu_st hv_st; omega
    · rw [hu'] at hu_st; rw [hv'] at hv_st; simp [stageOf] at hu_st hv_st; omega
    · rw [hu'] at hu_st; rw [hv'] at hv_st; simp [stageOf] at hu_st hv_st; omega
    · rw [hu'] at hu_st; rw [hv'] at hv_st; simp [stageOf] at hu_st hv_st; omega
    · rw [hu'] at hu_st; rw [hv'] at hv_st; simp [stageOf] at hu_st hv_st; omega
  -- 2. No attach edge is in M'
  have hno_attach : ∀ (k : Fin r) (b : Bool),
      s(e (.midPet k (if b then 1 else 0)), e (.midRail k b)) ∉ M' := by
    intro k b
    let A : Finset (Fin n) := Finset.univ.filter fun x => ∃ a, e.symm x = .midPet k a
    have hA_card : 2 ≤ A.card := by
      have h0 : e (.midPet k 0) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, e.symm_apply_apply _⟩⟩
      have h1 : e (.midPet k 1) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, e.symm_apply_apply _⟩⟩
      have hne : e (.midPet k 0) ≠ e (.midPet k 1) := by
        intro h; have := (LadderV.midPet.inj (e.injective h)).2; cases this
      have hsub : ({e (.midPet k 0), e (.midPet k 1)} : Finset (Fin n)) ⊆ A := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; exact this
    have hAc_card : 1 ≤ (Finset.univ \ A).card := by
      have hr0 : e (.right 0) ∈ Finset.univ \ A := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, A, Finset.mem_filter,
          Equiv.symm_apply_apply]; rintro ⟨_, h⟩; cases h
      exact Finset.card_pos.mpr ⟨_, hr0⟩
    have ha2 : e (.midPet k (if !b then 1 else 0)) ∈ A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, e.symm_apply_apply _⟩⟩
    refine not_mem_removable_of_two_edge_cut hrem A hA_card hAc_card
      (e (.midPet k (if b then 1 else 0))) (e (.midPet k (if !b then 1 else 0)))
      (e (.midRail k b)) (e (.midRail k (!b))) ha2 ?_
    intro u v huv hu hv
    rw [hG_adj] at huv
    obtain ⟨au, hau⟩ := (Finset.mem_filter.mp hu).2
    have hv_not : ¬ ∃ a, e.symm v = .midPet k a := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    rcases huv with (⟨a, b', hu', hv', _⟩ | ⟨k', a, b', hu', hv', _⟩ | ⟨a, b', hu', hv', _⟩) |
        ⟨t, ht, b', ⟨hu', hv'⟩ | ⟨hv', hu'⟩⟩ | ⟨k', b', ⟨hu', hv'⟩ | ⟨hv', hu'⟩⟩ |
        ⟨j, ⟨hu', hv'⟩ | ⟨hu', hv'⟩⟩
    · rw [hau] at hu'; cases hu'
    · rw [hau] at hu'; rcases LadderV.midPet.inj hu' with ⟨rfl, _⟩; exact absurd ⟨b', hv'⟩ hv_not
    · rw [hau] at hu'; cases hu'
    · rw [hau] at hu'; unfold railV at hu'; split_ifs at hu' <;> cases hu'
    · rw [hau] at hu'; unfold railV at hu'; split_ifs at hu' <;> cases hu'
    · rw [hau] at hu'; cases hu'
    · rw [hau] at hu'
      have hkEq : k = k' := (LadderV.midPet.inj hu').1
      have haEq : au = (if b' then 1 else 0) := (LadderV.midPet.inj hu').2
      subst hkEq; subst haEq
      have huE : u = e (.midPet k (if b' then 1 else 0)) := by rw [← hau, e.apply_symm_apply]
      have hvE : v = e (.midRail k b') := by rw [← hv', e.apply_symm_apply]
      rw [huE, hvE]
      by_cases hb : b' = b
      · subst hb; left; rfl
      · have hb' : b' = !b := by cases b' <;> cases b <;> first | rfl | exact absurd rfl hb
        subst hb'; right; rfl
    · rw [hau] at hu'; cases hu'
    · rw [hau] at hu'; cases hu'
  -- 3. Partition M' into left, midPet k, right, rung buckets
  let B_left := M'.filter fun x => ∀ v ∈ x, ∃ a, e.symm v = .left a
  let B_mid (k : Fin r) := M'.filter fun x => ∀ v ∈ x, ∃ a, e.symm v = .midPet k a
  let B_right := M'.filter fun x => ∀ v ∈ x, ∃ a, e.symm v = .right a
  let B_rung := M'.filter fun x => ∀ v ∈ x, ∃ j b, e.symm v = .rung j b
  have hcover : M' ⊆ B_left ∪ (Finset.univ.biUnion B_mid) ∪ B_right ∪ B_rung := by
    intro x hx
    have hxE : x ∈ G.edgeSet := hrem.1.1 hx
    induction x using Sym2.ind with
    | _ u v =>
      have huv : (ladderGraph hasK4 r d).Adj (e.symm u) (e.symm v) := (hG_adj u v).mp hxE
      rcases huv with (⟨a, b, hu', hv', _⟩ | ⟨k, a, b, hu', hv', _⟩ | ⟨a, b, hu', hv', _⟩) |
          ⟨t, ht, b, ⟨hu', hv'⟩ | ⟨hv', hu'⟩⟩ | ⟨k, b, ⟨hu', hv'⟩ | ⟨hv', hu'⟩⟩ |
          ⟨j, ⟨hu', hv'⟩ | ⟨hu', hv'⟩⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
        refine Finset.mem_filter.mpr ⟨hx, fun w hw => ?_⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact ⟨a, hu'⟩
        · exact ⟨b, hv'⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨hx, fun w hw => ?_⟩⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact ⟨a, hu'⟩
        · exact ⟨b, hv'⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        refine Finset.mem_filter.mpr ⟨hx, fun w hw => ?_⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact ⟨a, hu'⟩
        · exact ⟨b, hv'⟩
      · exfalso; apply hno_rail t ht b
        have : u = e (railV t (by omega) b) := by rw [← hu', e.apply_symm_apply]
        have : v = e (railV (t + 1) ht b) := by rw [← hv', e.apply_symm_apply]
        subst_vars; exact hx
      · exfalso; apply hno_rail t ht b
        have : v = e (railV t (by omega) b) := by rw [← hv', e.apply_symm_apply]
        have : u = e (railV (t + 1) ht b) := by rw [← hu', e.apply_symm_apply]
        subst_vars; rw [Sym2.eq_swap]; exact hx
      · exfalso; apply hno_attach k b
        have : u = e (.midRail k b) := by rw [← hu', e.apply_symm_apply]
        have : v = e (.midPet k (if b then 1 else 0)) := by rw [← hv', e.apply_symm_apply]
        subst_vars; rw [Sym2.eq_swap]; exact hx
      · exfalso; apply hno_attach k b
        have : v = e (.midRail k b) := by rw [← hv', e.apply_symm_apply]
        have : u = e (.midPet k (if b then 1 else 0)) := by rw [← hu', e.apply_symm_apply]
        subst_vars; exact hx
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, fun w hw => ?_⟩)
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact ⟨j, false, hu'⟩
        · exact ⟨j, true, hv'⟩
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, fun w hw => ?_⟩)
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact ⟨j, true, hu'⟩
        · exact ⟨j, false, hv'⟩
  -- 4. Bound each bucket
  have hB_left : B_left.card ≤ if hasK4 then 2 else 4 := by
    cases hasK4 with
    | true =>
      simp only [↓reduceIte]
      have hM_sub : graphMatching G B_left :=
        ⟨fun x hx => hrem.1.1 (Finset.mem_filter.mp hx).1,
         fun x hx y hy => hrem.1.2 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1⟩
      let A : Finset (Fin n) := Finset.univ.image (fun a : Fin 4 => e (.left a))
      have hA_card : A.card = 4 := by
        have hinj : Function.Injective (fun a : Fin 4 => e (LadderV.left (hasK4 := true) (r := r) (d := d) a)) :=
          fun _ _ h => LadderV.left.inj (e.injective h)
        rw [Finset.card_image_of_injective _ hinj]
        simp
      have h2 := matching_card_le_half_subset hM_sub (A := A) (fun x hx v hv => by
        obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hx).2 v hv
        exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, by rw [← ha, e.apply_symm_apply]⟩)
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      let ι : Fin 10 ↪ Fin n := ⟨fun a => e (.left a), fun _ _ h => LadderV.left.inj (e.injective h)⟩
      have hι : ∀ a : Fin 10, ι a = e (.left a) := fun _ => rfl
      have hB_eq : B_left = M'.filter fun x => ∀ v, v ∈ x → v ∈ Set.range ι := by
        ext x; simp only [B_left, Finset.mem_filter, Set.mem_range, hι]
        constructor <;> rintro ⟨hx, h⟩ <;> refine ⟨hx, fun v hv => ?_⟩
        · obtain ⟨a, ha⟩ := h v hv; exact ⟨a, by rw [← ha, e.apply_symm_apply]⟩
        · obtain ⟨a, rfl⟩ := h v hv; exact ⟨a, e.symm_apply_apply _⟩
      rw [hB_eq]
      apply petersen_gadget_matching_le_four hrem ι
      · intro u v
        rw [hG_adj, hι, hι, e.symm_apply_apply, e.symm_apply_apply]
        constructor
        · intro hadj
          rcases hadj with (⟨a, b, h1, h2, hab⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨_, _, h1, _, _⟩) |
              ⟨t, ht, b, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
          · cases h1; cases h2; exact (petGad_iff_petersen u v).mp hab
          · cases h1
          · cases h1
          · have hst := congrArg stageOf h2; rw [stageOf_railV] at hst; simp [stageOf] at hst
          · have hst := congrArg stageOf h1; rw [stageOf_railV] at hst; simp [stageOf] at hst
          · cases h1
          · cases h1
          · cases h1
          · cases h1
        · intro h; exact Or.inl (Or.inl ⟨u, v, rfl, rfl, (petGad_iff_petersen u v).mpr h⟩)
      · intro u y hy hadj
        rw [hG_adj, hι, e.symm_apply_apply] at hadj
        rcases hadj with (⟨a, b, h1, h2, _⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨_, _, h1, _, _⟩) |
            ⟨t, ht, b, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
        · exfalso; apply hy; exact ⟨b, by rw [hι, ← h2, e.apply_symm_apply]⟩
        · cases h1
        · cases h1
        · have hst := congrArg stageOf h1; rw [stageOf_railV] at hst; simp [stageOf] at hst
          subst hst; simp only [railV, ↓reduceDIte] at h1
          have := LadderV.left.inj h1; cases b <;> simp [leftTerm] at this <;> simp [this]
        · have hst := congrArg stageOf h1; rw [stageOf_railV] at hst; simp [stageOf] at hst
        · cases h1
        · cases h1
        · cases h1
        · cases h1
  have hB_mid : ∀ k : Fin r, (B_mid k).card ≤ 4 := by
    intro k
    let ι : Fin 10 ↪ Fin n := ⟨fun a => e (.midPet k a), fun _ _ h => (LadderV.midPet.inj (e.injective h)).2⟩
    have hι : ∀ a : Fin 10, ι a = e (.midPet k a) := fun _ => rfl
    have hB_eq : B_mid k = M'.filter fun x => ∀ v, v ∈ x → v ∈ Set.range ι := by
      ext x; simp only [B_mid, Finset.mem_filter, Set.mem_range, hι]
      constructor <;> rintro ⟨hx, h⟩ <;> refine ⟨hx, fun v hv => ?_⟩
      · obtain ⟨a, ha⟩ := h v hv; exact ⟨a, by rw [← ha, e.apply_symm_apply]⟩
      · obtain ⟨a, rfl⟩ := h v hv; exact ⟨a, e.symm_apply_apply _⟩
    rw [hB_eq]
    apply petersen_gadget_matching_le_four hrem ι
    · intro u v
      rw [hG_adj, hι, hι, e.symm_apply_apply, e.symm_apply_apply]
      constructor
      · intro hadj
        rcases hadj with (⟨_, _, h1, _, _⟩ | ⟨k', a, b, h1, h2, hab⟩ | ⟨_, _, h1, _, _⟩) |
            ⟨t, ht, b, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨h2, _⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
        · cases h1
        · rcases LadderV.midPet.inj h1 with ⟨rfl, rfl⟩
          rcases LadderV.midPet.inj h2 with ⟨_, rfl⟩
          exact (petGad_iff_petersen u v).mp hab
        · cases h1
        · unfold railV at h1; split_ifs at h1 <;> cases h1
        · unfold railV at h1; split_ifs at h1 <;> cases h1
        · cases h1
        · cases h2
        · cases h1
        · cases h1
      · intro h; exact Or.inl (Or.inr (Or.inl ⟨k, u, v, rfl, rfl, (petGad_iff_petersen u v).mpr h⟩))
    · intro u y hy hadj
      rw [hG_adj, hι, e.symm_apply_apply] at hadj
      rcases hadj with (⟨_, _, h1, _, _⟩ | ⟨k', a, b, h1, h2, _⟩ | ⟨_, _, h1, _, _⟩) |
          ⟨t, ht, b, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨k', b', ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
      · cases h1
      · rcases LadderV.midPet.inj h1 with ⟨rfl, rfl⟩
        exfalso; apply hy; exact ⟨b, by rw [hι, ← h2, e.apply_symm_apply]⟩
      · cases h1
      · unfold railV at h1; split_ifs at h1 <;> cases h1
      · unfold railV at h1; split_ifs at h1 <;> cases h1
      · cases h1
      · rcases LadderV.midPet.inj h1 with ⟨_, h⟩; cases b' <;> simp at h <;> simp [h]
      · cases h1
      · cases h1
  have hB_right : B_right.card ≤ 4 := by
    let ι : Fin 10 ↪ Fin n := ⟨fun a => e (.right a), fun _ _ h => LadderV.right.inj (e.injective h)⟩
    have hι : ∀ a : Fin 10, ι a = e (.right a) := fun _ => rfl
    have hB_eq : B_right = M'.filter fun x => ∀ v, v ∈ x → v ∈ Set.range ι := by
      ext x; simp only [B_right, Finset.mem_filter, Set.mem_range, hι]
      constructor <;> rintro ⟨hx, h⟩ <;> refine ⟨hx, fun v hv => ?_⟩
      · obtain ⟨a, ha⟩ := h v hv; exact ⟨a, by rw [← ha, e.apply_symm_apply]⟩
      · obtain ⟨a, rfl⟩ := h v hv; exact ⟨a, e.symm_apply_apply _⟩
    rw [hB_eq]
    apply petersen_gadget_matching_le_four hrem ι
    · intro u v
      rw [hG_adj, hι, hι, e.symm_apply_apply, e.symm_apply_apply]
      constructor
      · intro hadj
        rcases hadj with (⟨_, _, h1, _, _⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨a, b, h1, h2, hab⟩) |
            ⟨t, ht, b, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
        · cases h1
        · cases h1
        · cases h1; cases h2; exact (petGad_iff_petersen u v).mp hab
        · have hst := congrArg stageOf h1; rw [stageOf_railV] at hst; simp [stageOf] at hst; omega
        · have hst := congrArg stageOf h2; rw [stageOf_railV] at hst; simp [stageOf] at hst; omega
        · cases h1
        · cases h1
        · cases h1
        · cases h1
      · intro h; exact Or.inl (Or.inr (Or.inr ⟨u, v, rfl, rfl, (petGad_iff_petersen u v).mpr h⟩))
    · intro u y hy hadj
      rw [hG_adj, hι, e.symm_apply_apply] at hadj
      rcases hadj with (⟨_, _, h1, _, _⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨a, b, h1, h2, _⟩) |
          ⟨t, ht, b, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
      · cases h1
      · cases h1
      · exfalso; apply hy; exact ⟨b, by rw [hι, ← h2, e.apply_symm_apply]⟩
      · have hst := congrArg stageOf h1; rw [stageOf_railV] at hst; simp [stageOf] at hst; omega
      · have hst := congrArg stageOf h1; rw [stageOf_railV] at hst; simp [stageOf] at hst
        simp only [railV, show ¬(t + 1 = 0) by omega, show ¬(t + 1 ≤ r) by omega,
          show ¬(t + 1 ≤ r + d.val) by omega, ↓reduceDIte] at h1
        have := LadderV.right.inj h1; cases b <;> simp at this <;> simp [this]
      · cases h1
      · cases h1
      · cases h1
      · cases h1
  have hB_rung : B_rung.card ≤ if d.val = 2 then 1 else 0 := by
    by_cases hd2 : d.val = 2
    · simp only [hd2, ↓reduceIte]
      have hd1 : 1 ≤ d.val := by omega
      have hsub : B_rung ⊆ {s(e (.rung ⟨1, by omega⟩ false), e (.rung ⟨1, by omega⟩ true))} := by
        intro x hx
        have hxM := (Finset.mem_filter.mp hx).1
        have hxV := (Finset.mem_filter.mp hx).2
        have hxE : x ∈ G.edgeSet := hrem.1.1 hxM
        induction x using Sym2.ind with
        | _ u v =>
          have huv := (hG_adj u v).mp hxE
          obtain ⟨j, b, hu'⟩ := hxV u (by simp)
          rcases huv with (⟨_, _, h1, _, _⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨_, _, h1, _, _⟩) |
              ⟨t, ht, b', ⟨h1, h2⟩ | ⟨h2, h1⟩⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨_, h1⟩⟩ |
              ⟨j', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · rw [hu'] at h1; cases h1
          · rw [hu'] at h1; cases h1
          · rw [hu'] at h1; cases h1
          · exfalso; apply hno_rail t ht b'
            have : u = e (railV t (by omega) b') := by rw [← h1, e.apply_symm_apply]
            have : v = e (railV (t + 1) ht b') := by rw [← h2, e.apply_symm_apply]
            subst_vars; exact hxM
          · exfalso; apply hno_rail t ht b'
            have : v = e (railV t (by omega) b') := by rw [← h2, e.apply_symm_apply]
            have : u = e (railV (t + 1) ht b') := by rw [← h1, e.apply_symm_apply]
            subst_vars; rw [Sym2.eq_swap]; exact hxM
          · rw [hu'] at h1; cases h1
          · rw [hu'] at h1; cases h1
          · have hj1 : j'.val = 1 := by
              by_contra hne
              have hj0 : j' = ⟨0, hd1⟩ := Fin.ext (by have := j'.isLt; dsimp; omega)
              rw [hj0] at h1 h2
              apply hf hd1
              have : u = e (.rung ⟨0, hd1⟩ false) := by rw [← h1, e.apply_symm_apply]
              have : v = e (.rung ⟨0, hd1⟩ true) := by rw [← h2, e.apply_symm_apply]
              subst_vars; exact hxM
            have hjEq : j' = ⟨1, by omega⟩ := Fin.ext hj1
            rw [hjEq] at h1 h2
            have : u = e (.rung ⟨1, by omega⟩ false) := by rw [← h1, e.apply_symm_apply]
            have : v = e (.rung ⟨1, by omega⟩ true) := by rw [← h2, e.apply_symm_apply]
            subst_vars; simp
          · have hj1 : j'.val = 1 := by
              by_contra hne
              have hj0 : j' = ⟨0, hd1⟩ := Fin.ext (by have := j'.isLt; dsimp; omega)
              rw [hj0] at h1 h2
              apply hf hd1
              have : u = e (.rung ⟨0, hd1⟩ true) := by rw [← h1, e.apply_symm_apply]
              have : v = e (.rung ⟨0, hd1⟩ false) := by rw [← h2, e.apply_symm_apply]
              subst_vars; rw [Sym2.eq_swap]; exact hxM
            have hjEq : j' = ⟨1, by omega⟩ := Fin.ext hj1
            rw [hjEq] at h1 h2
            have : u = e (.rung ⟨1, by omega⟩ true) := by rw [← h1, e.apply_symm_apply]
            have : v = e (.rung ⟨1, by omega⟩ false) := by rw [← h2, e.apply_symm_apply]
            subst_vars; simp [Sym2.eq_swap]
      exact (Finset.card_le_card hsub).trans (by simp)
    · simp only [hd2, ↓reduceIte]
      have hemp : B_rung = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hxM := (Finset.mem_filter.mp hx).1
        have hxV := (Finset.mem_filter.mp hx).2
        have hxE : x ∈ G.edgeSet := hrem.1.1 hxM
        induction x using Sym2.ind with
        | _ u v =>
          have huv := (hG_adj u v).mp hxE
          obtain ⟨j, b, hu'⟩ := hxV u (by simp)
          have hd1 : 1 ≤ d.val := by have := j.isLt; omega
          rcases huv with (⟨_, _, h1, _, _⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨_, _, h1, _, _⟩) |
              ⟨t, ht, b', ⟨h1, h2⟩ | ⟨h2, h1⟩⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨_, h1⟩⟩ |
              ⟨j', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · rw [hu'] at h1; cases h1
          · rw [hu'] at h1; cases h1
          · rw [hu'] at h1; cases h1
          · apply hno_rail t ht b'
            have : u = e (railV t (by omega) b') := by rw [← h1, e.apply_symm_apply]
            have : v = e (railV (t + 1) ht b') := by rw [← h2, e.apply_symm_apply]
            subst_vars; exact hxM
          · apply hno_rail t ht b'
            have : v = e (railV t (by omega) b') := by rw [← h2, e.apply_symm_apply]
            have : u = e (railV (t + 1) ht b') := by rw [← h1, e.apply_symm_apply]
            subst_vars; rw [Sym2.eq_swap]; exact hxM
          · rw [hu'] at h1; cases h1
          · rw [hu'] at h1; cases h1
          · have hj0 : j' = ⟨0, hd1⟩ := Fin.ext (by have := j'.isLt; have := d.isLt; dsimp; omega)
            rw [hj0] at h1 h2; apply hf hd1
            have : u = e (.rung ⟨0, hd1⟩ false) := by rw [← h1, e.apply_symm_apply]
            have : v = e (.rung ⟨0, hd1⟩ true) := by rw [← h2, e.apply_symm_apply]
            subst_vars; exact hxM
          · have hj0 : j' = ⟨0, hd1⟩ := Fin.ext (by have := j'.isLt; have := d.isLt; dsimp; omega)
            rw [hj0] at h1 h2; apply hf hd1
            have : u = e (.rung ⟨0, hd1⟩ true) := by rw [← h1, e.apply_symm_apply]
            have : v = e (.rung ⟨0, hd1⟩ false) := by rw [← h2, e.apply_symm_apply]
            subst_vars; rw [Sym2.eq_swap]; exact hxM
      rw [hemp]; simp
  have h1 := Finset.card_le_card hcover
  have h2 : (B_left ∪ Finset.univ.biUnion B_mid ∪ B_right ∪ B_rung).card ≤
      B_left.card + (Finset.univ.biUnion B_mid).card + B_right.card + B_rung.card := by
    have ha := Finset.card_union_le (B_left ∪ Finset.univ.biUnion B_mid ∪ B_right) B_rung
    have hb := Finset.card_union_le (B_left ∪ Finset.univ.biUnion B_mid) B_right
    have hc := Finset.card_union_le B_left (Finset.univ.biUnion B_mid)
    omega
  have hmid_sum : (Finset.univ.biUnion B_mid).card ≤ 4 * r := by
    calc (Finset.univ.biUnion B_mid).card
        ≤ ∑ k : Fin r, (B_mid k).card := Finset.card_biUnion_le
      _ ≤ ∑ _k : Fin r, 4 := Finset.sum_le_sum (fun k _ => hB_mid k)
      _ = 4 * r := by simp [mul_comm]
  omega

private lemma ladder_main (hasK4 : Bool) (r : ℕ) (d : Fin 3) (n : ℕ)
    (hn : n = (if hasK4 then 4 else 10) + 12 * r + 2 * d.val + 10) :
    ∃ G : SimpleGraph (Fin n), graphCubic G ∧ graphKConnected G 2 ∧
      (∃ f ∈ G.edgeSet, removableMaximum G 2 f ((n + 4) / 3)) ∧
      (n % 6 = 2 → ∀ f ∈ G.edgeSet, removableMaximum G 2 f ((n + 4) / 3)) := by
  subst hn
  let N := (if hasK4 then 4 else 10) + 12 * r + 2 * d.val + 10
  let e : LadderV hasK4 r d ≃ Fin N := Fintype.equivFinOfCardEq (ladderV_card hasK4 r d)
  let G : SimpleGraph (Fin N) := (ladderGraph hasK4 r d).map e.toEmbedding
  have hN_ge : 14 ≤ N := by dsimp [N]; cases hasK4 <;> simp <;> omega
  have hcubic : graphCubic G := graphCubic_congr e _ (ladderGraph_deg3 hasK4 r d)
  have hrem_mk : ∀ (cL : Bool) (cM : Fin r → Bool) (cR : Bool) (wR : Bool),
      graphRemovable G 2 ((ladderMatchV hasK4 r d cL cM cR wR).image (Sym2.map e)) := by
    intro cL cM cR wR
    refine ⟨ladderMatch_graphMatching hasK4 r d e cL cM cR wR, ?_⟩
    have hH2 : graphKConnected ((ladderRemGraph hasK4 r d cL cM cR).map e.toEmbedding) 2 :=
      graphKConnected_two_of_map e _ (by omega) (ladderRemGraph_2conn hasK4 r d cL cM cR)
    apply graphKConnected_mono _ hH2
    intro u v huv
    rw [SimpleGraph.map_adj] at huv
    rcases huv with ⟨a, b, hab, ha, hb⟩
    have hdel := ladderRemGraph_le_deleteEdges hasK4 r d cL cM cR wR hab
    rw [SimpleGraph.deleteEdges_adj] at hdel ⊢
    refine ⟨by rw [SimpleGraph.map_adj]; exact ⟨a, b, hdel.1, ha, hb⟩, ?_⟩
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨y, hy, hyEq⟩
    have hsu : s(u, v) = Sym2.map e s(a, b) := by rw [← ha, ← hb]; rfl
    have : y = s(a, b) := Sym2.map.injective e.injective (hyEq.trans hsu)
    subst this
    exact hdel.2 hy
  have hG2 : graphKConnected G 2 :=
    graphKConnected_mono (SimpleGraph.deleteEdges_le _) (hrem_mk false (fun _ => false) false false).2
  have hbound_eq : (if hasK4 then 2 else 4) + 4 * r + 4 + (if d.val = 2 then 1 else 0) = (N + 4) / 3 := by
    dsimp [N]; rcases d with ⟨dv, hdv⟩; by_cases h2 : dv = 2 <;> cases hasK4 <;> simp [h2] <;> omega
  by_cases hd0 : d.val = 0
  · have hM0_card : ((ladderMatchV hasK4 r d false (fun _ => false) false false).image (Sym2.map e)).card = (N + 4) / 3 := by
      rw [Finset.card_image_of_injective _ (Sym2.map.injective e.injective), ladderMatchV_card]
      dsimp [N]; cases hasK4 <;> simp [hd0] <;> omega
    have hM1_card : ((ladderMatchV hasK4 r d true (fun _ => true) true false).image (Sym2.map e)).card = (N + 4) / 3 := by
      rw [Finset.card_image_of_injective _ (Sym2.map.injective e.injective), ladderMatchV_card]
      dsimp [N]; cases hasK4 <;> simp [hd0] <;> omega
    have hdisj : Disjoint
        ((ladderMatchV hasK4 r d false (fun _ => false) false false).image (Sym2.map e))
        ((ladderMatchV hasK4 r d true (fun _ => true) true false).image (Sym2.map e)) := by
      rw [Finset.disjoint_left]; intro x hx0 hx1
      rcases Finset.mem_image.mp hx0 with ⟨y0, hy0, rfl⟩
      rcases Finset.mem_image.mp hx1 with ⟨y1, hy1, hyEq⟩
      have : y1 = y0 := Sym2.map.injective e.injective hyEq
      subst this
      unfold ladderMatchV at hy0 hy1
      rcases Finset.mem_union.mp hy0 with h1 | hR0
      · rcases Finset.mem_union.mp h1 with h2 | hRi0
        · rcases Finset.mem_union.mp h2 with hL0 | hM0
          · rcases Finset.mem_union.mp hy1 with h1' | hR1
            · rcases Finset.mem_union.mp h1' with h2' | hRi1
              · rcases Finset.mem_union.mp h2' with hL1 | hM1
                · cases hasK4
                  · rcases Finset.mem_image.mp hL0 with ⟨z0, hz0, rfl⟩
                    rcases Finset.mem_image.mp hL1 with ⟨z1, hz1, hzEq⟩
                    have hinj : Function.Injective (LadderV.left (hasK4 := false) (r := r) (d := d)) :=
                      fun _ _ h => LadderV.left.inj h
                    have := Sym2.map.injective hinj hzEq
                    subst this; exact Finset.disjoint_left.mp mP_disjoint hz0 hz1
                  · rcases Finset.mem_image.mp hL0 with ⟨z0, hz0, rfl⟩
                    rcases Finset.mem_image.mp hL1 with ⟨z1, hz1, hzEq⟩
                    have hinj : Function.Injective (LadderV.left (hasK4 := true) (r := r) (d := d)) :=
                      fun _ _ h => LadderV.left.inj h
                    have := Sym2.map.injective hinj hzEq
                    subst this; exact Finset.disjoint_left.mp mK_disjoint hz0 hz1
                · induction y1 using Sym2.ind with
                  | _ u v =>
                    obtain ⟨_, hu0⟩ := ladderLeftMatch_mem hL0 u (by simp)
                    obtain ⟨_, hk⟩ := ladderMidMatch_mem hM1
                    obtain ⟨_, hu1⟩ := hk u (by simp); rw [hu0] at hu1; cases hu1
              · induction y1 using Sym2.ind with
                | _ u v =>
                  obtain ⟨_, hu0⟩ := ladderLeftMatch_mem hL0 u (by simp)
                  obtain ⟨_, hu1⟩ := ladderRightMatch_mem hRi1 u (by simp); rw [hu0] at hu1; cases hu1
            · unfold ladderRung1Match at hR1; simp at hR1
          · rcases Finset.mem_union.mp hy1 with h1' | hR1
            · rcases Finset.mem_union.mp h1' with h2' | hRi1
              · rcases Finset.mem_union.mp h2' with hL1 | hM1
                · induction y1 using Sym2.ind with
                  | _ u v =>
                    obtain ⟨_, hk⟩ := ladderMidMatch_mem hM0
                    obtain ⟨_, hu0⟩ := hk u (by simp)
                    obtain ⟨_, hu1⟩ := ladderLeftMatch_mem hL1 u (by simp); rw [hu0] at hu1; cases hu1
                · rcases Finset.mem_biUnion.mp hM0 with ⟨k0, _, hk0⟩
                  rcases Finset.mem_biUnion.mp hM1 with ⟨k1, _, hk1⟩
                  rcases Finset.mem_image.mp hk0 with ⟨z0, hz0, rfl⟩
                  rcases Finset.mem_image.mp hk1 with ⟨z1, hz1, hzEq⟩
                  induction z0 using Sym2.ind with
                  | _ a0 b0 =>
                    have hmem' : LadderV.midPet (hasK4 := hasK4) (r := r) (d := d) k0 a0 ∈ Sym2.map (LadderV.midPet (hasK4 := hasK4) (r := r) (d := d) k1) z1 := by rw [hzEq]; simp
                    rcases Sym2.mem_map.mp hmem' with ⟨_, _, ha⟩
                    have hkEq : k1 = k0 := (LadderV.midPet.inj ha).1
                    subst hkEq
                    have hinj : Function.Injective (LadderV.midPet (hasK4 := hasK4) (r := r) (d := d) k1) :=
                      fun _ _ h => (LadderV.midPet.inj h).2
                    have := Sym2.map.injective hinj hzEq
                    subst this; exact Finset.disjoint_left.mp mP_disjoint hz0 hz1
              · induction y1 using Sym2.ind with
                | _ u v =>
                  obtain ⟨_, hk⟩ := ladderMidMatch_mem hM0
                  obtain ⟨_, hu0⟩ := hk u (by simp)
                  obtain ⟨_, hu1⟩ := ladderRightMatch_mem hRi1 u (by simp); rw [hu0] at hu1; cases hu1
            · unfold ladderRung1Match at hR1; simp at hR1
        · rcases Finset.mem_union.mp hy1 with h1' | hR1
          · rcases Finset.mem_union.mp h1' with h2' | hRi1
            · rcases Finset.mem_union.mp h2' with hL1 | hM1
              · induction y1 using Sym2.ind with
                | _ u v =>
                  obtain ⟨_, hu0⟩ := ladderRightMatch_mem hRi0 u (by simp)
                  obtain ⟨_, hu1⟩ := ladderLeftMatch_mem hL1 u (by simp); rw [hu0] at hu1; cases hu1
              · induction y1 using Sym2.ind with
                | _ u v =>
                  obtain ⟨_, hu0⟩ := ladderRightMatch_mem hRi0 u (by simp)
                  obtain ⟨_, hk⟩ := ladderMidMatch_mem hM1
                  obtain ⟨_, hu1⟩ := hk u (by simp); rw [hu0] at hu1; cases hu1
            · rcases Finset.mem_image.mp hRi0 with ⟨z0, hz0, rfl⟩
              rcases Finset.mem_image.mp hRi1 with ⟨z1, hz1, hzEq⟩
              have hinj : Function.Injective (LadderV.right (hasK4 := hasK4) (r := r) (d := d)) :=
                fun _ _ h => LadderV.right.inj h
              have := Sym2.map.injective hinj hzEq
              subst this; exact Finset.disjoint_left.mp mP_disjoint hz0 hz1
          · unfold ladderRung1Match at hR1; simp at hR1
      · unfold ladderRung1Match at hR0; simp at hR0
    have hall : ∀ f ∈ G.edgeSet, removableMaximum G 2 f ((N + 4) / 3) := by
      intro f _
      refine ⟨?_, ?_⟩
      · by_cases hf0 : f ∈ (ladderMatchV hasK4 r d false (fun _ => false) false false).image (Sym2.map e)
        · exact ⟨_, hrem_mk true (fun _ => true) true false, Finset.disjoint_left.mp hdisj hf0, hM1_card.symm⟩
        · exact ⟨_, hrem_mk false (fun _ => false) false false, hf0, hM0_card.symm⟩
      · rintro m ⟨M', hrem', _, rfl⟩
        have hle := ladder_upper_bound hasK4 r d e hrem' (fun hd => by omega)
        omega
    have hf0 : s(e (.right 0), e (.right 4)) ∈ G.edgeSet := by
      change G.Adj (e (.right 0)) (e (.right 4))
      rw [SimpleGraph.map_adj]
      exact ⟨.right 0, .right 4, Or.inl (Or.inr (Or.inr ⟨0, 4, rfl, rfl, by decide⟩)), rfl, rfl⟩
    exact ⟨G, hcubic, hG2, ⟨_, hf0, hall _ hf0⟩, fun _ => hall⟩
  · have hd_ge1 : 1 ≤ d.val := by omega
    have hN_mod : N % 6 ≠ 2 := by dsimp [N]; have := d.isLt; cases hasK4 <;> simp <;> omega
    let f0 : Sym2 (Fin N) := s(e (.rung ⟨0, hd_ge1⟩ false), e (.rung ⟨0, hd_ge1⟩ true))
    have hf0_edge : f0 ∈ G.edgeSet := by
      change G.Adj (e (.rung ⟨0, hd_ge1⟩ false)) (e (.rung ⟨0, hd_ge1⟩ true))
      rw [SimpleGraph.map_adj]
      exact ⟨.rung ⟨0, hd_ge1⟩ false, .rung ⟨0, hd_ge1⟩ true,
        Or.inr (Or.inr (Or.inr ⟨⟨0, hd_ge1⟩, Or.inl ⟨rfl, rfl⟩⟩)), rfl, rfl⟩
    let M := (ladderMatchV hasK4 r d false (fun _ => false) false true).image (Sym2.map e)
    have hM_card : M.card = (N + 4) / 3 := by
      rw [Finset.card_image_of_injective _ (Sym2.map.injective e.injective), ladderMatchV_card]
      dsimp [N]; have := d.isLt; by_cases h2 : d.val = 2 <;> cases hasK4 <;> simp [h2] <;> omega
    have hf0_notMem : f0 ∉ M := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨y, hy, hyEq⟩
      have hyV : y = s(.rung ⟨0, hd_ge1⟩ false, .rung ⟨0, hd_ge1⟩ true) :=
        Sym2.map.injective e.injective (by simpa [f0] using hyEq)
      subst hyV
      unfold ladderMatchV at hy
      rcases Finset.mem_union.mp hy with h1 | hR
      · rcases Finset.mem_union.mp h1 with h2 | hRi
        · rcases Finset.mem_union.mp h2 with hL | hM
          · obtain ⟨_, h⟩ := ladderLeftMatch_mem hL (.rung ⟨0, hd_ge1⟩ false) (by simp); cases h
          · obtain ⟨_, hk⟩ := ladderMidMatch_mem hM
            obtain ⟨_, h⟩ := hk (.rung ⟨0, hd_ge1⟩ false) (by simp); cases h
        · obtain ⟨_, h⟩ := ladderRightMatch_mem hRi (.rung ⟨0, hd_ge1⟩ false) (by simp); cases h
      · unfold ladderRung1Match at hR
        split_ifs at hR with h
        · rw [Finset.mem_singleton] at hR
          rcases Sym2.eq_iff.mp hR with ⟨h1, _⟩ | ⟨h1, _⟩
          · have := congrArg Fin.val (LadderV.rung.inj h1).1; simp at this
          · have := congrArg Fin.val (LadderV.rung.inj h1).1; simp at this
        · simp at hR
    refine ⟨G, hcubic, hG2, ⟨f0, hf0_edge, ⟨M, hrem_mk false (fun _ => false) false true, hf0_notMem, hM_card.symm⟩, ?_⟩,
      fun h => absurd h hN_mod⟩
    rintro m ⟨M', hrem', hf0', rfl⟩
    have hle := ladder_upper_bound hasK4 r d e hrem' (fun _ => hf0')
    omega

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn heven
  obtain ⟨k, hk⟩ := heven
  by_cases h4 : n = 4
  · subst h4; exact base_n4
  by_cases h6 : n = 6
  · subst h6; exact base_n6
  by_cases h8 : n = 8
  · subst h8; exact base_n8
  by_cases h10 : n = 10
  · subst h10; exact base_n10
  by_cases h12 : n = 12
  · subst h12; exact base_n12
  have h14 : 14 ≤ n := by omega
  let r := (n - 14) / 12
  let m := (n - 14) % 12
  have hm_even : m % 2 = 0 := by omega
  have hm_lt : m < 12 := Nat.mod_lt _ (by omega)
  have hdecomp : n = 14 + 12 * r + m := by omega
  by_cases hm6 : m < 6
  · exact ladder_main true r ⟨m / 2, by omega⟩ n (by simp; omega)
  · exact ladder_main false r ⟨(m - 6) / 2, by omega⟩ n (by simp; omega)
