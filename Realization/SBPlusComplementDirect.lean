/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import Realization.SBPlusOrd
import Realization.QStarRoutes

/-!
# Lemma 8.3c through the printed complementation route

The older proof in `SBPlusOrd.lean` proves that the abstract `FourCorner` predicate is closed under
complementation.  The printed proof starts one level earlier, at a Y-family pivot.  It transports
the quotient clique-sum through complementation, applies the printed converse of Theorem 7.6 to the
shifted complementary quotient family, applies Lemma 8.3b there, and identifies the relevant
degree by its value as an order statistic.  Ties may change the vertex occupying a position, so the
last bridge deliberately proves equality of values rather than equality of vertices.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

namespace Brualdi.RealizationGraph.SBPlusOrd

open Brualdi.Ledger
open Brualdi.RealizationGraph
open scoped symmDiff

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ## Complementation of quotient families -/

private def neighborComplement (v : V) (S : Finset V) : Finset V :=
  Sᶜ.erase v

private theorem pivot_not_mem_of_hasRealizationWithNeighborSet
    {d : V → ℕ} {v : V} {S : Finset V}
    (hS : HasRealizationWithNeighborSet d v S) : v ∉ S := by
  intro hvS
  obtain ⟨G, hG⟩ := hS
  have hv : v ∈ G.neighborFinset v := by
    rwa [hG]
  exact G.graph.irrefl ((G.mem_neighborFinset v v).mp hv)

private theorem neighborComplement_involutive {v : V} {S : Finset V} (hvS : v ∉ S) :
    neighborComplement v (neighborComplement v S) = S := by
  classical
  ext u
  by_cases huv : u = v
  · subst u
    simp [neighborComplement, hvS]
  · simp [neighborComplement, huv]

private theorem degree_le_card_sub_one_of_graphical_direct {d : V → ℕ}
    (hd : Graphical d) (u : V) : d u ≤ Fintype.card V - 1 := by
  obtain ⟨G, hG, hdegree⟩ := hd
  letI := hG
  have hlt := G.degree_lt_card_verts u
  rw [hdegree u] at hlt
  omega

private theorem hasRealizationWithNeighborSet_complement
    {d : V → ℕ} {v : V} {S : Finset V}
    (hS : HasRealizationWithNeighborSet d v S) :
    HasRealizationWithNeighborSet (fun u => Fintype.card V - 1 - d u) v
      (neighborComplement v S) := by
  classical
  obtain ⟨G, hG⟩ := hS
  refine ⟨complementRealization G, ?_⟩
  change G.graphᶜ.neighborFinset v = neighborComplement v S
  have hG' : G.graph.neighborFinset v = S := by
    simpa [Realization.neighborFinset] using hG
  rw [SimpleGraph.neighborFinset_compl, hG']
  exact Finset.sdiff_singleton_eq_erase v Sᶜ

private theorem hasRealizationWithNeighborSet_uncomplement
    {d : V → ℕ} (hd : Graphical d) {v : V} {S : Finset V}
    (hS : HasRealizationWithNeighborSet (fun u => Fintype.card V - 1 - d u) v S) :
    HasRealizationWithNeighborSet d v (neighborComplement v S) := by
  classical
  obtain ⟨G, hG⟩ := hS
  let Gc : Realization d :=
    { graph := G.graphᶜ
      adjDecidable := by infer_instance
      degree_eq := by
        intro u
        rw [SimpleGraph.degree_compl, G.degree_eq]
        have hdu := degree_le_card_sub_one_of_graphical_direct hd u
        omega }
  refine ⟨Gc, ?_⟩
  change G.graphᶜ.neighborFinset v = neighborComplement v S
  have hG' : G.graph.neighborFinset v = S := by
    simpa [Realization.neighborFinset] using hG
  rw [SimpleGraph.neighborFinset_compl, hG']
  exact Finset.sdiff_singleton_eq_erase v Sᶜ

private noncomputable def quotientComplementEquivDirect {d : V → ℕ} {v : V}
    (hd : Graphical d) :
    QuotientV d v ≃ QuotientV (fun u => Fintype.card V - 1 - d u) v where
  toFun S := ⟨neighborComplement v S.val,
    hasRealizationWithNeighborSet_complement S.property⟩
  invFun S := ⟨neighborComplement v S.val,
    hasRealizationWithNeighborSet_uncomplement hd S.property⟩
  left_inv S := by
    apply Subtype.ext
    exact neighborComplement_involutive
      (pivot_not_mem_of_hasRealizationWithNeighborSet S.property)
  right_inv S := by
    apply Subtype.ext
    exact neighborComplement_involutive
      (pivot_not_mem_of_hasRealizationWithNeighborSet S.property)

private theorem neighborComplement_symmDiff {v : V} {S T : Finset V}
    (hvS : v ∉ S) (hvT : v ∉ T) :
    neighborComplement v S ∆ neighborComplement v T = S ∆ T := by
  classical
  ext u
  by_cases huv : u = v
  · subst u
    simp [neighborComplement, hvS, hvT, Finset.mem_symmDiff]
  · simp [neighborComplement, huv, Finset.mem_symmDiff] <;> tauto

private noncomputable def quotientComplementIsoDirect {d : V → ℕ} {v : V}
    (hd : Graphical d) :
    quotientGraph d v ≃g
      quotientGraph (fun u => Fintype.card V - 1 - d u) v where
  toEquiv := quotientComplementEquivDirect hd
  map_rel_iff' := by
    intro S T
    have hvS := pivot_not_mem_of_hasRealizationWithNeighborSet S.property
    have hvT := pivot_not_mem_of_hasRealizationWithNeighborSet T.property
    have hne : quotientComplementEquivDirect hd S ≠ quotientComplementEquivDirect hd T ↔
        S ≠ T := not_congr (quotientComplementEquivDirect hd).apply_eq_iff_eq
    simp only [quotientGraph, SimpleGraph.fromRel_adj]
    change
      ((quotientComplementEquivDirect hd S ≠ quotientComplementEquivDirect hd T) ∧
        (((neighborComplement v S.val ∆ neighborComplement v T.val).card = 2) ∨
          ((neighborComplement v T.val ∆ neighborComplement v S.val).card = 2))) ↔
        (S ≠ T ∧ ((S.val ∆ T.val).card = 2 ∨ (T.val ∆ S.val).card = 2))
    rw [hne, neighborComplement_symmDiff hvS hvT,
      neighborComplement_symmDiff hvT hvS]

private theorem graphical_of_yFamilyPivot {d : V → ℕ} {v : V}
    (h : YFamilyPivot d v) : Graphical d := by
  obtain ⟨A, _B, _hbad⟩ := h
  obtain ⟨G, _hG⟩ := A.property
  exact ⟨G.graph, G.adjDecidable, G.degree_eq⟩

private def exchangeGraphIsoOfFamilyEq
    {F P : Finset (Finset V)} (h : F = P) :
    QStar.exchangeGraph F ≃g QStar.exchangeGraph P := by
  subst P
  exact RelIso.refl _

/-- The complement of a Y-family pivot is again a Y-family pivot.  The proof does not merely
transport the old universal pair: it classifies the shifted complementary family with the printed
converse of Theorem 7.6 and then uses the canonical pair of the resulting Y-family. -/
private theorem yFamilyPivot_complement_direct {d : V → ℕ} {v : V}
    (h : YFamilyPivot d v) :
    YFamilyPivot (fun u => Fintype.card V - 1 - d u) v := by
  classical
  let dc : V → ℕ := fun u => Fintype.card V - 1 - d u
  obtain ⟨A, B, hbad⟩ := h
  have hd : Graphical d := graphical_of_yFamilyPivot ⟨A, B, hbad⟩
  let e : quotientGraph d v ≃g quotientGraph dc v := quotientComplementIsoDirect hd
  have hbadc : (quotientGraph dc v).IsCliqueSum (e A) (e B) :=
    QStar.isCliqueSum_map_iso e hbad
  obtain ⟨inst, hvmax, hmono⟩ := exists_pivotMaximal_degreeAntitone_order dc v
  letI : LinearOrder V := inst
  let F := realizableNeighborhoods dc v
  let φ := quotientIsoExchange dc v
  have hFne : F.Nonempty :=
    ⟨(e A).val, mem_realizableNeighborhoods.mpr (e A).property⟩
  have hshift : QStar.IsShifted F (dc v) :=
    quotientFamily_isShifted dc v hvmax hmono hFne
  have hbadF : QStar.IsCliqueSum F (φ (e A)) (φ (e B)) :=
    QStar.isCliqueSum_map_iso φ hbadc
  obtain ⟨r, s, hrG, hrU, hsC, hclass⟩ :=
    QStar.shifted_cliqueSum_is_yFamily_direct hshift hbadF
  obtain ⟨hI, hM, hcanon, _hOuter, _hInner, _hDisjoint, _hParts, _hAdj⟩ :=
    QStar.yFamily_isCliqueSum hrG hrU hsC
  let ψ : QStar.exchangeGraph F ≃g
      QStar.exchangeGraph (QStar.yFamily (QStar.usedGround F) (dc v) r s) :=
    exchangeGraphIsoOfFamilyEq hclass
  have hcanonF : (QStar.exchangeGraph F).IsCliqueSum
      (ψ.symm ⟨QStar.initialSegment (QStar.usedGround F) (dc v), hI⟩)
      (ψ.symm ⟨QStar.secondInitialSegment (QStar.usedGround F) (dc v), hM⟩) :=
    QStar.isCliqueSum_map_iso ψ.symm hcanon
  exact ⟨
    φ.symm (ψ.symm ⟨QStar.initialSegment (QStar.usedGround F) (dc v), hI⟩),
    φ.symm (ψ.symm ⟨QStar.secondInitialSegment (QStar.usedGround F) (dc v), hM⟩),
    QStar.isCliqueSum_map_iso φ.symm hcanonF⟩

/-! ## Degree values at the two middle positions -/

private theorem groundAway_card (v : V) :
    (Finset.univ.erase v).card = Fintype.card V - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

private theorem fourCorner_a_value_counts
    {d : V → ℕ} {v : V} {C₀ : Finset V} {c a b x : V}
    (hfc : FourCorner d v C₀ c a b x) :
    let W := Finset.univ.erase v
    d v ≤ (W.filter (fun u => d a ≤ d u)).card ∧
      W.card - d v + 1 ≤ (W.filter (fun u => d u ≤ d a)).card := by
  classical
  let W := Finset.univ.erase v
  let S := insert a (insert c C₀)
  let P := insert c C₀
  let T := W \ P
  have hScard : S.card = d v := by
    simpa [S, hfc.not_mem.1, hfc.not_mem.2.1, hfc.distinct.1.symm] using hfc.card
  have hSsubW : S ⊆ W := by
    intro u hu
    have huv : u ≠ v := by
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hfc.ne_pivot.2.1
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hfc.ne_pivot.1
      · exact fun huv => hfc.pivot_not_mem (huv ▸ hu)
    simp [W, huv]
  have hSsubHigh : S ⊆ W.filter (fun u => d a ≤ d u) := by
    intro u hu
    refine Finset.mem_filter.mpr ⟨hSsubW hu, ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact le_rfl
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hfc.ordered.2.2
    · exact hfc.ordered.2.2.trans (hfc.top_block u hu)
  have hHigh : d v ≤ (W.filter (fun u => d a ≤ d u)).card := by
    rw [← hScard]
    exact Finset.card_le_card hSsubHigh
  have hPcard : P.card + 1 = d v := by
    simpa [P, hfc.not_mem.1] using hfc.card
  have hPsubW : P ⊆ W := by
    intro u hu
    have huv : u ≠ v := by
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hfc.ne_pivot.1
      · exact fun huv => hfc.pivot_not_mem (huv ▸ hu)
    simp [W, huv]
  have hTcard : T.card = W.card - d v + 1 := by
    rw [show T.card = W.card - P.card by
      exact Finset.card_sdiff_of_subset hPsubW]
    have hdvW : d v ≤ W.card := hScard ▸ Finset.card_le_card hSsubW
    omega
  have hTsubLow : T ⊆ W.filter (fun u => d u ≤ d a) := by
    intro u hu
    have huW := (Finset.mem_sdiff.mp hu).1
    have huP := (Finset.mem_sdiff.mp hu).2
    refine Finset.mem_filter.mpr ⟨huW, ?_⟩
    have huv : u ≠ v := by simpa [W] using huW
    have huc : u ≠ c := by intro h; exact huP (by simp [P, h])
    have huC : u ∉ C₀ := by intro h; exact huP (by simp [P, h])
    by_cases hua : u = a
    · subst u; exact le_rfl
    by_cases hub : u = b
    · subst u; exact hfc.ordered.2.1
    by_cases hux : u = x
    · subst u; exact hfc.ordered.1.trans hfc.ordered.2.1
    exact (hfc.tail u huv huC huc hua hub hux).trans
      (hfc.ordered.1.trans hfc.ordered.2.1)
  refine ⟨hHigh, ?_⟩
  rw [← hTcard]
  exact Finset.card_le_card hTsubLow

private theorem fourCorner_b_value_counts
    {d : V → ℕ} {v : V} {C₀ : Finset V} {c a b x : V}
    (hfc : FourCorner d v C₀ c a b x) :
    let W := Finset.univ.erase v
    d v + 1 ≤ (W.filter (fun u => d b ≤ d u)).card ∧
      W.card - d v ≤ (W.filter (fun u => d u ≤ d b)).card := by
  classical
  let W := Finset.univ.erase v
  let S := insert b (insert a (insert c C₀))
  let P := insert a (insert c C₀)
  let T := W \ P
  have hScard : S.card = d v + 1 := by
    have hcard := hfc.card
    simp [S, hfc.not_mem.1, hfc.not_mem.2.1, hfc.not_mem.2.2.1,
      hfc.distinct.1.symm, hfc.distinct.2.1.symm,
      hfc.distinct.2.2.2.1.symm] at ⊢
    omega
  have hSsubW : S ⊆ W := by
    intro u hu
    have huv : u ≠ v := by
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hfc.ne_pivot.2.2.1
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hfc.ne_pivot.2.1
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hfc.ne_pivot.1
      · exact fun huv => hfc.pivot_not_mem (huv ▸ hu)
    simp [W, huv]
  have hSsubHigh : S ⊆ W.filter (fun u => d b ≤ d u) := by
    intro u hu
    refine Finset.mem_filter.mpr ⟨hSsubW hu, ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact le_rfl
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hfc.ordered.2.1
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hfc.ordered.2.1.trans hfc.ordered.2.2
    · exact hfc.ordered.2.1.trans (hfc.ordered.2.2.trans (hfc.top_block u hu))
  have hHigh : d v + 1 ≤ (W.filter (fun u => d b ≤ d u)).card := by
    rw [← hScard]
    exact Finset.card_le_card hSsubHigh
  have hPcard : P.card = d v := by
    simpa [P, hfc.not_mem.1, hfc.not_mem.2.1, hfc.distinct.1.symm] using hfc.card
  have hPsubW : P ⊆ W := by
    intro u hu
    have huv : u ≠ v := by
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hfc.ne_pivot.2.1
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hfc.ne_pivot.1
      · exact fun huv => hfc.pivot_not_mem (huv ▸ hu)
    simp [W, huv]
  have hTcard : T.card = W.card - d v := by
    rw [show T.card = W.card - P.card by
      exact Finset.card_sdiff_of_subset hPsubW, hPcard]
  have hTsubLow : T ⊆ W.filter (fun u => d u ≤ d b) := by
    intro u hu
    have huW := (Finset.mem_sdiff.mp hu).1
    have huP := (Finset.mem_sdiff.mp hu).2
    refine Finset.mem_filter.mpr ⟨huW, ?_⟩
    have huv : u ≠ v := by simpa [W] using huW
    have hua : u ≠ a := by intro h; exact huP (by simp [P, h])
    have huc : u ≠ c := by intro h; exact huP (by simp [P, h])
    have huC : u ∉ C₀ := by intro h; exact huP (by simp [P, h])
    by_cases hub : u = b
    · subst u; exact le_rfl
    by_cases hux : u = x
    · subst u; exact hfc.ordered.1
    exact (hfc.tail u huv huC huc hua hub hux).trans hfc.ordered.1
  refine ⟨hHigh, ?_⟩
  rw [← hTcard]
  exact Finset.card_le_card hTsubLow

private theorem orderStatistic_value_unique (W : Finset V) (f : V → ℕ)
    (k p q : ℕ) (hk : k ≤ W.card)
    (hpHigh : k ≤ (W.filter (fun u => p ≤ f u)).card)
    (hpLow : W.card - k + 1 ≤ (W.filter (fun u => f u ≤ p)).card)
    (hqHigh : k ≤ (W.filter (fun u => q ≤ f u)).card)
    (hqLow : W.card - k + 1 ≤ (W.filter (fun u => f u ≤ q)).card) :
    p = q := by
  by_contra hpq
  rcases lt_or_gt_of_ne hpq with hpq | hqp
  · let A := W.filter (fun u => q ≤ f u)
    let B := W.filter (fun u => f u ≤ p)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro u huA huB
      have hA := (Finset.mem_filter.mp huA).2
      have hB := (Finset.mem_filter.mp huB).2
      omega
    have hsub : A ∪ B ⊆ W := by
      exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    change k ≤ A.card at hqHigh
    change W.card - k + 1 ≤ B.card at hpLow
    omega
  · let A := W.filter (fun u => p ≤ f u)
    let B := W.filter (fun u => f u ≤ q)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro u huA huB
      have hA := (Finset.mem_filter.mp huA).2
      have hB := (Finset.mem_filter.mp huB).2
      omega
    have hsub : A ∪ B ⊆ W := by
      exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    change k ≤ A.card at hpHigh
    change W.card - k + 1 ≤ B.card at hqLow
    omega

/-! ## Lemma 8.3c -/

/-- **Lemma 8.3c (complementation), printed route.** At a Y-family pivot, the value in the
`c₂` position is at most the pivot degree.  `FourCorner` supplies the position semantically; the
extra `YFamilyPivot` hypothesis is exactly the printed premise that makes the complementary
quotient a shifted clique-sum. -/
theorem lemma_8_3c_complementation_direct
    {d : V → ℕ} {v : V} {C₀ : Finset V} {c a b x : V}
    (hpivot : YFamilyPivot d v) (hfc : FourCorner d v C₀ c a b x) :
    d a ≤ d v := by
  classical
  let N := Fintype.card V - 1
  let dc : V → ℕ := fun u => N - d u
  let W := Finset.univ.erase v
  have hd : Graphical d := graphical_of_yFamilyPivot hpivot
  have hdle : ∀ u, d u ≤ N := by
    intro u
    exact degree_le_card_sub_one_of_graphical_direct hd u
  have hpivotc : YFamilyPivot dc v := by
    simpa [dc, N] using yFamilyPivot_complement_direct hpivot
  obtain ⟨C₀', c', a', b', x', hfc'⟩ := fourCorner_of_yFamilyPivot hpivotc
  have hbound := lemma_8_3b_one_sided_bound hfc'
  have haCounts := fourCorner_a_value_counts hfc
  have hbCounts := fourCorner_b_value_counts hfc'
  have hWcard : W.card = N := by
    simpa [W, N] using groundAway_card v
  have hHighFilter :
      W.filter (fun u => dc u ≤ dc b') = W.filter (fun u => d b' ≤ d u) := by
    ext u
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨huW, hu⟩
      refine ⟨huW, ?_⟩
      dsimp [dc] at hu
      have huLe := hdle u
      have hbLe := hdle b'
      omega
    · rintro ⟨huW, hu⟩
      refine ⟨huW, ?_⟩
      dsimp [dc]
      have huLe := hdle u
      have hbLe := hdle b'
      omega
  have hLowFilter :
      W.filter (fun u => dc b' ≤ dc u) = W.filter (fun u => d u ≤ d b') := by
    ext u
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨huW, hu⟩
      refine ⟨huW, ?_⟩
      dsimp [dc] at hu
      have huLe := hdle u
      have hbLe := hdle b'
      omega
    · rintro ⟨huW, hu⟩
      refine ⟨huW, ?_⟩
      dsimp [dc]
      have huLe := hdle u
      have hbLe := hdle b'
      omega
  have haHigh : d v ≤ (W.filter (fun u => d a ≤ d u)).card := by
    simpa [W] using haCounts.1
  have haLow : W.card - d v + 1 ≤ (W.filter (fun u => d u ≤ d a)).card := by
    simpa [W] using haCounts.2
  have hbHigh : d v ≤ (W.filter (fun u => d b' ≤ d u)).card := by
    have h := hbCounts.2
    change W.card - dc v ≤ (W.filter (fun u => dc u ≤ dc b')).card at h
    rw [hHighFilter] at h
    dsimp [dc] at h
    rw [hWcard] at h
    rw [Nat.sub_sub_self (hdle v)] at h
    exact h
  have hbLow : W.card - d v + 1 ≤ (W.filter (fun u => d u ≤ d b')).card := by
    have h := hbCounts.1
    change dc v + 1 ≤ (W.filter (fun u => dc b' ≤ dc u)).card at h
    rw [hLowFilter] at h
    dsimp [dc] at h
    rw [hWcard]
    exact h
  have hdvW : d v ≤ W.card := by
    have := hdle v
    omega
  have habValue : d a = d b' :=
    orderStatistic_value_unique W d (d v) (d a) (d b') hdvW
      haHigh haLow hbHigh hbLow
  dsimp [dc, N] at hbound
  have hva := hdle v
  have hba := hdle b'
  omega

#print axioms lemma_8_3c_complementation_direct
#print axioms lemma_8_3c_complementation

/-! ## Corollary 8.4, the shared degree, by monotonicity

The printed proof: the number of vertices of degree greater than `t` is nonincreasing in `t`, and at
a Y-family pivot of degree `k` it equals `k - 1`, which is strictly increasing in `k`.  So two
Y-family pivots cannot have different degrees.  `yFamilyPivot_same_degree` proves the same statement
by counting the vertices of degree at least `d w`. -/

/-- At a Y-family pivot the degree is at least two. -/
private theorem two_le_degree_of_yFamilyPivot {d : V → ℕ} {v : V} (h : YFamilyPivot d v) :
    2 ≤ d v := by
  obtain ⟨C₀, c, a, b, x, hfc⟩ := fourCorner_of_yFamilyPivot h
  have := hfc.card
  omega

private theorem yFamilyPivot_degree_le_of_monotone {d : V → ℕ} {v w : V}
    (hv : YFamilyPivot d v) (hw : YFamilyPivot d w) : d w ≤ d v := by
  classical
  by_contra hnot
  have hvw : d v < d w := Nat.lt_of_not_ge hnot
  have hsub :
      Finset.univ.filter (fun u => d w < d u) ⊆ Finset.univ.filter (fun u => d v < d u) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    omega
  have hle := Finset.card_le_card hsub
  rw [yFamilyPivot_card_above hw, yFamilyPivot_card_above hv] at hle
  have := two_le_degree_of_yFamilyPivot hv
  omega

/-- **Corollary 8.4, shared degree, as printed.** -/
theorem yFamilyPivot_same_degree_direct {d : V → ℕ} {v w : V}
    (hv : YFamilyPivot d v) (hw : YFamilyPivot d w) : d w = d v :=
  Nat.le_antisymm (yFamilyPivot_degree_le_of_monotone hv hw)
    (yFamilyPivot_degree_le_of_monotone hw hv)

#print axioms yFamilyPivot_same_degree_direct

end Brualdi.RealizationGraph.SBPlusOrd
