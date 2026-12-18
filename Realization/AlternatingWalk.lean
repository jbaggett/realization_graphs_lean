import Realization.Observation0

/-!
# Alternating walks between two realizations

The walk is encoded by its partially switched graph. Each extension consumes two unused
edges of opposite colors; the number of edges still disagreeing with the target decreases.
Degrees record the two open ends, so repeated vertices require no special treatment.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unnecessarySimpa false

namespace Brualdi.RealizationGraph.AlternatingWalk

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def addEdge (G : SimpleGraph V) (p q : V) : SimpleGraph V where
  Adj s t := G.Adj s t ∨ (s ≠ t ∧ ((s = p ∧ t = q) ∨ (s = q ∧ t = p)))
  symm := ⟨by
    intro s t h
    rcases h with h | ⟨h, h'⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.symm, by tauto⟩⟩
  loopless := ⟨by intro s; simp⟩

def removeEdge (G : SimpleGraph V) (p q : V) : SimpleGraph V where
  Adj s t := G.Adj s t ∧ ¬ ((s = p ∧ t = q) ∨ (s = q ∧ t = p))
  symm := ⟨by intro s t h; exact ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨by intro s; simp⟩

noncomputable instance (G : SimpleGraph V) (p q : V) :
    DecidableRel (addEdge G p q).Adj := Classical.decRel _
noncomputable instance (G : SimpleGraph V) (p q : V) :
    DecidableRel (removeEdge G p q).Adj := Classical.decRel _

theorem addEdge_neighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    {p q : V} (hpq : p ≠ q) (w : V) :
    (addEdge G p q).neighborFinset w =
      if w = p then insert q (G.neighborFinset w)
      else if w = q then insert p (G.neighborFinset w) else G.neighborFinset w := by
  classical
  ext z
  by_cases hwp : w = p
  · subst w
    by_cases hz : z = q <;> simp_all [addEdge, eq_comm, or_comm, and_comm]
  · by_cases hwq : w = q
    · subst w
      by_cases hz : z = p <;> simp_all [addEdge, eq_comm, or_comm, and_comm]
    · simp [addEdge, hwp, hwq]

theorem removeEdge_neighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    {p q : V} (hpq : p ≠ q) (w : V) :
    (removeEdge G p q).neighborFinset w =
      if w = p then (G.neighborFinset w).erase q
      else if w = q then (G.neighborFinset w).erase p else G.neighborFinset w := by
  classical
  ext z
  by_cases hwp : w = p
  · subst w
    simp [removeEdge, hpq, eq_comm, and_comm]
  · by_cases hwq : w = q
    · subst w
      simp [removeEdge, hpq, hpq.symm, eq_comm, and_comm]
    · simp [removeEdge, hwp, hwq]

theorem addEdge_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    {p q : V} (hpq : p ≠ q) (hno : ¬ G.Adj p q) (w : V) :
    (addEdge G p q).degree w = G.degree w + (if w = p then 1 else 0) +
      (if w = q then 1 else 0) := by
  classical
  rw [SimpleGraph.degree, addEdge_neighbors G hpq]
  by_cases hwp : w = p
  · subst w
    simp [hpq, hno]
  · by_cases hwq : w = q
    · subst w
      have hno' : ¬ G.Adj q p := fun h => hno h.symm
      simp [hpq.symm, hno']
    · simp [hwp, hwq]

theorem removeEdge_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    {p q : V} (hedge : G.Adj p q) (w : V) :
    (removeEdge G p q).degree w + (if w = p then 1 else 0) +
      (if w = q then 1 else 0) = G.degree w := by
  classical
  rw [SimpleGraph.degree, removeEdge_neighbors G hedge.ne]
  by_cases hwp : w = p
  · subst w
    have hpos := hedge.degree_pos_left
    simp only [ite_true, hedge.ne, ite_false, add_zero]
    rw [Finset.card_erase_of_mem (by simpa using hedge)]
    change G.degree p - 1 + 1 = G.degree p
    omega
  · by_cases hwq : w = q
    · subst w
      have hpos := hedge.degree_pos_right
      simp only [hedge.ne', ite_false, ite_true, add_zero]
      rw [Finset.card_erase_of_mem (by simpa using hedge.symm)]
      change G.degree q - 1 + 1 = G.degree q
      omega
    · simp [hwp, hwq]


/-- No edge outside the union is introduced and no common edge is removed. -/
def Between (E F H : SimpleGraph V) : Prop :=
  ∀ s t, (E.Adj s t ∧ F.Adj s t → H.Adj s t) ∧
    (H.Adj s t → E.Adj s t ∨ F.Adj s t)

/-- Switching the same used edges in the other realization. -/
def mirror (E F H : SimpleGraph V) : SimpleGraph V where
  Adj s t := (E.Adj s t ∧ F.Adj s t) ∨
    ((E.Adj s t ∨ F.Adj s t) ∧ ¬ H.Adj s t)
  symm := ⟨by
    intro s t h
    simp only [SimpleGraph.adj_comm] at h ⊢
    exact h⟩
  loopless := ⟨by intro s; simp⟩

noncomputable local instance allAdj (G : SimpleGraph V) : DecidableRel G.Adj :=
  Classical.decRel _

private theorem degree_sum_indicator (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
    G.degree w = ∑ z : V, if G.Adj w z then 1 else 0 := by
  classical
  change (G.neighborFinset w).card = _
  rw [SimpleGraph.neighborFinset_eq_filter]
  simp

/-- Pointwise conservation gives degree conservation, including repeated visits. -/
theorem mirror_degree (E F H : SimpleGraph V)
    [DecidableRel E.Adj] [DecidableRel F.Adj] [DecidableRel H.Adj] (h : Between E F H) (w : V) :
    (mirror E F H).degree w + H.degree w = E.degree w + F.degree w := by
  classical
  simp only [degree_sum_indicator, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  have hz := h w z
  by_cases he : E.Adj w z <;> by_cases hf : F.Adj w z <;>
    by_cases hh : H.Adj w z <;> simp_all [mirror]

noncomputable def excess (H F : SimpleGraph V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun e => H.Adj e.1 e.2 ∧ ¬ F.Adj e.1 e.2)

/-- Two consecutive edges of the walk are unused: both still disagree with `F`. -/
theorem transfer_between {E F H : SimpleGraph V} (hb : Between E F H)
    {y z t : V} (hyt : H.Adj y t) (hfyt : ¬ F.Adj y t)
    (hfzt : F.Adj z t) (hzt : ¬ H.Adj z t) :
    Between E F (transferGraph H y z t) := by
  intro s r
  constructor
  · rintro ⟨he, hf⟩
    left
    refine ⟨(hb s r).1 ⟨he, hf⟩, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hfyt hf
    · exact hfyt hf.symm
  · rintro (⟨hh, _⟩ | ⟨_, hnew⟩)
    · exact (hb s r).2 hh
    · right
      rcases hnew with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hfzt
      · exact hfzt.symm

/-- Finiteness: a two-edge extension strictly reduces the unused blue edge set. -/
theorem transfer_excess_lt {F H : SimpleGraph V} {y z t : V}
    (hyt : H.Adj y t) (hfyt : ¬ F.Adj y t)
    (hfzt : F.Adj z t) :
    (excess (transferGraph H y z t) F).card < (excess H F).card := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro e he
    simp only [excess, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    refine ⟨?_, he.2⟩
    rcases he.1 with ⟨hh, _⟩ | ⟨_, hnew⟩
    · exact hh
    · rcases hnew with ⟨hs, hr⟩ | ⟨hs, hr⟩
      · exact (he.2 (by simpa [hs, hr] using hfzt)).elim
      · exact (he.2 (by simpa [hs, hr] using hfzt.symm)).elim
  · intro heq
    have hm : (y, t) ∈ excess H F := by simp [excess, hyt, hfyt]
    rw [← heq] at hm
    have hyz : y ≠ z := by intro h; subst z; exact hfyt hfzt
    simpa [excess, transferGraph, hyz, hyt.ne] using hm

/-- Degree comparison supplies an edge in the required color. -/
theorem exists_excess_edge {H F : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel F.Adj] {w : V}
    (hdeg : F.degree w < H.degree w) : ∃ t, H.Adj w t ∧ ¬ F.Adj w t := by
  classical
  have hnot : ¬ H.neighborFinset w ⊆ F.neighborFinset w := by
    intro hs
    have hc := Finset.card_le_card hs
    exact (not_le_of_gt hdeg) hc
  obtain ⟨t, ht, ht'⟩ := Finset.not_subset.mp hnot
  exact ⟨t, by simpa using ht, by simpa using ht'⟩

/-- At an internal vertex, an unused blue arrival leaves an unused red departure. -/
theorem exists_opposite_edge {H F : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel F.Adj] {y t : V}
    (hdeg : H.degree t ≤ F.degree t) (hyt : H.Adj y t) (hfyt : ¬ F.Adj y t) :
    ∃ z, F.Adj z t ∧ ¬ H.Adj z t := by
  classical
  by_contra hn
  have hs : F.neighborFinset t ⊆ H.neighborFinset t := by
    intro z hz
    have hf : F.Adj z t := ((F.mem_neighborFinset t z).mp hz).symm
    by_contra hz'
    exact hn ⟨z, hf, fun h => hz' (by simpa using h.symm)⟩
  have hstrict : F.neighborFinset t ⊂ H.neighborFinset t := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hs, ?_⟩
    intro heq
    have hy : y ∈ F.neighborFinset t := by rw [heq]; simpa using hyt.symm
    exact hfyt ((F.mem_neighborFinset t y).mp hy).symm
  have hc := Finset.card_lt_card hstrict
  change F.degree t < H.degree t at hc
  omega


/-- Closing an odd prefix with an existing edge cancels both open degree surpluses. -/
noncomputable def closePrefix {d : V → ℕ} (H : SimpleGraph V)
    [DecidableRel H.Adj] {v y : V}
    (hdeg : ∀ w, H.degree w = d w + (if w = v then 1 else 0) +
      (if w = y then 1 else 0)) (hvy : H.Adj v y) : Realization d where
  graph := removeEdge H v y
  adjDecidable := allAdj _
  degree_eq := by
    intro w
    have hh := removeEdge_degree H hvy w
    have hd := hdeg w
    omega

/-- A blue return can also be switched in the other realization. -/
noncomputable def mirrorRealization {d : V → ℕ} (E F : Realization d) (H : Realization d)
    (hb : Between E.graph F.graph H.graph) : Realization d where
  graph := mirror E.graph F.graph H.graph
  adjDecidable := allAdj _
  degree_eq := by
    intro w
    have hh := mirror_degree E.graph F.graph H.graph hb w
    have he : E.graph.degree w = d w := by convert E.degree_eq w
    have hf : F.graph.degree w = d w := by convert F.degree_eq w
    have hd : H.graph.degree w = d w := by convert H.degree_eq w
    rw [he, hf, hd] at hh
    omega

/-- Removing a blue return preserves the interval between the original graphs. -/
theorem remove_between {E F H : SimpleGraph V} (hb : Between E F H)
    {v y : V} (hf : ¬ F.Adj v y) : Between E F (removeEdge H v y) := by
  intro s t
  constructor
  · rintro ⟨he, hf'⟩
    refine ⟨(hb s t).1 ⟨he, hf'⟩, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hf hf'
    · exact hf hf'.symm
  · intro hh
    exact (hb s t).2 hh.1


private theorem transfer_degree_balance (H : SimpleGraph V) [DecidableRel H.Adj]
    {y z t : V} (hyt : H.Adj y t) (hzt : ¬ H.Adj z t) (hyz : y ≠ z)
    (hztne : z ≠ t) (w : V) :
    (transferGraph H y z t).degree w + (if w = y then 1 else 0) =
      H.degree w + (if w = z then 1 else 0) := by
  by_cases hwy : w = y
  · subst w
    rw [transferGraph_degree_x hyt hzt hyz]
    have hp := hyt.degree_pos_left
    simp only [ite_true, hyz, ite_false, add_zero]
    omega
  · by_cases hwz : w = z
    · subst w
      rw [transferGraph_degree_y hzt hyz hztne]
      simp [hyz.symm]
    · by_cases hwt : w = t
      · subst w
        rw [transferGraph_degree_z hyt hzt hztne]
        simp [hwy, hwz]
      · rw [transferGraph_degree_other hwy hwz hwt]
        simp [hwy, hwz]

/-- The three possible first returns, with both switches in the even-return case.

The second alternative is the odd return: the current endpoint `y` is the vertex
immediately before the final two edges. Closing the current prefix with `yv`
therefore cuts at that occurrence, without discarding any earlier visit to `y`.
-/
theorem first_return_switch {d : V → ℕ} (E F : Realization d) {v a : V}
    (hfa : F.graph.Adj v a) (hea : ¬ E.graph.Adj v a) (U : Finset V)
    (hU : ∀ y ∈ U, E.graph.Adj v y)
    (hconf : ∀ t, F.graph.Adj v t → ¬ E.graph.Adj v t → t ≠ a →
      ∀ y, E.graph.Adj t y → y ∈ U) :
    (∃ y, E.graph.Adj v y ∧ ¬ F.graph.Adj v y ∧
      HasRealizationWithNeighborSet d v ((insert a (E.neighborFinset v)).erase y) ∧
      HasRealizationWithNeighborSet d v (insert y ((F.neighborFinset v).erase a))) ∨
    (∃ y ∈ U,
      HasRealizationWithNeighborSet d v ((insert a (E.neighborFinset v)).erase y)) := by
  classical
  let Result : Prop :=
    (∃ y, E.graph.Adj v y ∧ ¬ F.graph.Adj v y ∧
      HasRealizationWithNeighborSet d v ((insert a (E.neighborFinset v)).erase y) ∧
      HasRealizationWithNeighborSet d v (insert y ((F.neighborFinset v).erase a))) ∨
    (∃ y ∈ U,
      HasRealizationWithNeighborSet d v ((insert a (E.neighborFinset v)).erase y))
  have run : ∀ n (H : SimpleGraph V), (excess H F.graph).card = n →
      ∀ y, y ≠ v → Between E.graph F.graph H →
      (∀ w, H.degree w = d w + (if w = v then 1 else 0) +
        (if w = y then 1 else 0)) →
      (∀ w, H.Adj v w ↔ E.graph.Adj v w ∨ w = a) → Result := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro H hn y hyv hb hd hs
      have close (hvy : H.Adj v y) :
          HasRealizationWithNeighborSet d v ((insert a (E.neighborFinset v)).erase y) := by
        refine ⟨closePrefix H hd hvy, ?_⟩
        ext w
        simp only [Realization.mem_neighborFinset, Finset.mem_erase, Finset.mem_insert]
        change (H.Adj v w ∧ ¬ ((v = v ∧ w = y) ∨ (v = y ∧ w = v))) ↔ _
        rw [hs w]
        simp [hyv.symm, and_comm, or_comm]
      have hdy : F.graph.degree y < H.degree y := by
        have hy := hd y
        rw [F.degree_eq y]
        simp only [hyv, ite_false, ite_true, add_zero] at hy
        omega
      obtain ⟨t, hyt, hfyt⟩ := exists_excess_edge hdy
      have heyt : E.graph.Adj y t := ((hb y t).2 hyt).resolve_right hfyt
      by_cases htv : t = v
      · subst t
        have hey : E.graph.Adj v y := heyt.symm
        have hfy : ¬ F.graph.Adj v y := fun h => hfyt h.symm
        let R := closePrefix H hd hyt.symm
        have hrb : Between E.graph F.graph R.graph := remove_between hb hfy
        refine Or.inl ⟨y, hey, hfy, close hyt.symm, ?_⟩
        refine ⟨mirrorRealization E F R hrb, ?_⟩
        ext w
        simp only [Realization.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
        change (mirror E.graph F.graph (removeEdge H v y)).Adj v w ↔ _
        have hyane : y ≠ a := by intro h; subst y; exact hea hey
        by_cases hwa : w = a
        · subst w
          simp [mirror, removeEdge, hs, hea, hfa, hyane.symm, hyv.symm]
        · by_cases hwy : w = y
          · subst w
            simp [mirror, removeEdge, hey, hfy, hyane]
          · simp [mirror, removeEdge, hs, hwa, hwy, hyv.symm]
            tauto
      · have hdt : H.degree t ≤ F.graph.degree t := by
          have ht := hd t
          rw [F.degree_eq t]
          simp only [htv, hyt.ne', ite_false, add_zero] at ht
          omega
        obtain ⟨z, hfzt, hzt⟩ := exists_opposite_edge hdt hyt hfyt
        have hyz : y ≠ z := by intro h; subst z; exact hfyt hfzt
        by_cases hzv : z = v
        · subst z
          have hevt : ¬ E.graph.Adj v t := fun h => hzt ((hs t).mpr (Or.inl h))
          have hta : t ≠ a := fun h => hzt ((hs t).mpr (Or.inr h))
          have hyU := hconf t hfzt hevt hta y heyt.symm
          exact Or.inr ⟨y, hyU, close ((hs y).mpr (Or.inl (hU y hyU)))⟩
        · let H' := transferGraph H y z t
          have hlt : (excess H' F.graph).card < n := by
            rw [← hn]
            exact transfer_excess_lt hyt hfyt hfzt
          apply ih _ hlt H' rfl z hzv (transfer_between hb hyt hfyt hfzt hzt)
          · intro w
            have hbal : H'.degree w + (if w = y then 1 else 0) =
                H.degree w + (if w = z then 1 else 0) := by
              convert transfer_degree_balance H hyt hzt hyz hfzt.ne w
            have hw := hd w
            have result : H'.degree w = d w + (if w = v then 1 else 0) +
                (if w = z then 1 else 0) := by omega
            convert result
          · intro w
            change (H.Adj v w ∧ ¬ ((v = y ∧ w = t) ∨ (v = t ∧ w = y))) ∨
                (v ≠ w ∧ ((v = z ∧ w = t) ∨ (v = t ∧ w = z))) ↔ _
            simpa [hyv.symm, Ne.symm hzv, Ne.symm htv] using hs w
  apply run _ (addEdge E.graph v a) rfl a hfa.ne'
  · intro s t
    constructor
    · intro h; exact Or.inl h.1
    · rintro (he | ⟨_, hn⟩)
      · exact Or.inl he
      · right
        rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hfa
        · exact hfa.symm
  · intro w
    have hh := addEdge_degree E.graph hfa.ne hea w
    rw [E.degree_eq w] at hh
    convert hh
  · intro w
    by_cases hwa : w = a
    · subst w; simp [addEdge, hfa.ne]
    · simp [addEdge, hwa, hfa.ne]


/-- Repeated neighborhood exchange confines the neighbors to a sufficiently large top block.
The exchange hypothesis is supplied by the existing proof of manuscript Theorem 5.3. -/
theorem confine_neighborhood (d : V → ℕ) (v : V) (U : Finset V)
    (hgraph : Graphical d) (hvU : v ∉ U) (hsize : d v ≤ U.card)
    (htop : ∀ i ∈ U, ∀ j, j ∉ U → j ≠ v → d j ≤ d i)
    (exchange : ∀ (S : Finset V) (i j : V), HasRealizationWithNeighborSet d v S →
      j ∈ S → i ∉ S → i ≠ v → d j ≤ d i →
      HasRealizationWithNeighborSet d v (insert i (S.erase j))) :
    ∃ G : Realization d, G.neighborFinset v ⊆ U := by
  classical
  have run : ∀ n (S : Finset V), (S \ U).card = n →
      HasRealizationWithNeighborSet d v S →
      ∃ G : Realization d, G.neighborFinset v ⊆ U := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hn hS
      obtain ⟨G, hG⟩ := hS
      by_cases hsub : S ⊆ U
      · exact ⟨G, by rwa [hG]⟩
      obtain ⟨j, hjS, hjU⟩ := Finset.not_subset.mp hsub
      have hcard : S.card = d v := by
        rw [← hG]
        exact G.degree_eq v
      have hnot : ¬ U ⊆ S := by
        intro hu
        have hproper : U ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hu, by
          intro heq; exact hjU (heq ▸ hjS)⟩
        have hc := Finset.card_lt_card hproper
        omega
      obtain ⟨i, hiU, hiS⟩ := Finset.not_subset.mp hnot
      have hiv : i ≠ v := by intro h; subst i; exact hvU hiU
      have hjv : j ≠ v := by
        intro h; subst j
        have hloop : G.graph.Adj v v := (G.mem_neighborFinset v v).mp (by rwa [hG])
        exact G.graph.irrefl hloop
      have hnew := exchange S i j ⟨G, hG⟩ hjS hiS hiv (htop i hiU j hjU hjv)
      have heq : insert i (S.erase j) \ U = (S \ U).erase j := by
        ext w
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        by_cases hwi : w = i
        · subst w; simp [hiU]
        · simp [hwi, and_assoc, and_left_comm]
      have hlt : (insert i (S.erase j) \ U).card < n := by
        rw [heq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hjS, hjU⟩)]
        have hp : 0 < (S \ U).card := Finset.card_pos.mpr ⟨j, by simp [hjS, hjU]⟩
        omega
      exact ih _ hlt _ rfl hnew
  let G := realizationOfGraphical hgraph
  exact run _ (G.neighborFinset v) rfl ⟨G, rfl⟩

end Brualdi.RealizationGraph.AlternatingWalk
