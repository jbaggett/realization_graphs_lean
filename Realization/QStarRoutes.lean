/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import Realization.QStarDirect

/-!
# The printed routes for Corollary 7.3 and Theorem 7.6

This file follows the arguments printed in Sections 7.3 and 7.5.  In particular, the triangle in
Corollary 7.3 is obtained from one of the two first arm members, and the converse direction of
Theorem 7.6 excludes the join member by the printed induced four-cycle.
-/

namespace Brualdi.RealizationGraph.QStar

open Brualdi.Ledger
open scoped symmDiff

universe u

variable {α : Type u} [LinearOrder α] [DecidableEq α]

/-! ## Elementary coordinate tools used by both printed routes -/

private theorem routes_mem_usedGround {F : Finset (Finset α)} {X : Finset α}
    (hX : X ∈ F) : X ⊆ usedGround F := by
  intro x hx
  rw [usedGround, Finset.mem_biUnion]
  exact ⟨X, hX, hx⟩

private theorem routes_complete_of_small_ground
    {F : Finset (Finset α)} {k : ℕ} (hF : IsShifted F k)
    (hsmall : k ≤ 1 ∨ (usedGround F).card ≤ k + 1) :
    ∀ U V : ExchangeV F, U ≠ V → (exchangeGraph F).Adj U V := by
  intro U V hUV
  have hcard : U.val.card = V.val.card :=
    (hF.2.1 U.val U.prop).trans (hF.2.1 V.val V.prop).symm
  have hdiff : (U.val \ V.val).Nonempty := Finset.sdiff_nonempty.mpr (by
    intro hsub
    apply hUV
    apply Subtype.ext
    exact Finset.eq_of_subset_of_card_le hsub hcard.ge)
  have hdiffPos : 1 ≤ (U.val \ V.val).card := Finset.one_le_card.mpr hdiff
  have hdiffLe : (U.val \ V.val).card ≤ 1 := by
    rcases hsmall with hk | hG
    · exact (Finset.card_le_card (Finset.sdiff_subset.trans (by rfl))).trans (by
        rw [hF.2.1 U.val U.prop]
        omega)
    · have hVGround : V.val ⊆ usedGround F := routes_mem_usedGround V.prop
      have hUGround : U.val ⊆ usedGround F := routes_mem_usedGround U.prop
      have hsub : U.val \ V.val ⊆ usedGround F \ V.val := by
        intro x hx
        exact Finset.mem_sdiff.mpr
          ⟨hUGround (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
      have hdisj : Disjoint V.val (usedGround F \ V.val) := Finset.disjoint_sdiff
      have hunion : V.val ∪ (usedGround F \ V.val) = usedGround F :=
        Finset.union_sdiff_of_subset hVGround
      have hcount := Finset.card_union_of_disjoint hdisj
      rw [hunion, hF.2.1 V.val V.prop] at hcount
      have := Finset.card_le_card hsub
      omega
  have hone : (U.val \ V.val).card = 1 := by omega
  simp only [exchangeGraph, SimpleGraph.fromRel_adj]
  refine ⟨hUV, Or.inl ((card_symmDiff_eq_two_iff hcard).mpr hone)⟩

private theorem routes_galeLE_insert_same {C D : Finset α} {x : α}
    (hxC : x ∉ C) (hxD : x ∉ D) (hCD : GaleLE C D) :
    GaleLE (insert x C) (insert x D) := by
  intro t
  simp only [Finset.filter_insert]
  by_cases htx : t ≤ x
  · rw [if_pos htx, if_pos htx, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem]
    · exact Nat.add_le_add_right (hCD t) 1
    · intro hx
      exact hxD (Finset.mem_filter.mp hx).1
    · intro hx
      exact hxC (Finset.mem_filter.mp hx).1
  · rw [if_neg htx, if_neg htx]
    exact hCD t

private theorem routes_initialSegment_ambient_lowerClosed
    {F : Finset (Finset α)} {k j : ℕ} (hF : IsShifted F k) :
    ∀ x ∈ initialSegment (usedGround F) j, ∀ y, y < x →
      y ∈ initialSegment (usedGround F) j := by
  intro x hx y hyx
  exact initialSegment_downwardClosed
    (fun e he z hze => usedGround_downwardClosed hF he hze) hx hyx

private theorem routes_coordinate_data (G : Finset α) {k : ℕ}
    (hk : 2 ≤ k) (hG : k + 2 ≤ G.card) :
    ∃ a b c d : α,
      groundPosition G (k - 1) = {a} ∧ groundPosition G k = {b} ∧
      groundPosition G (k + 1) = {c} ∧ groundPosition G (k + 2) = {d} ∧
      a < b ∧ b < c ∧ c < d := by
  let ia : Fin G.card := ⟨k - 2, by omega⟩
  let ib : Fin G.card := ⟨k - 1, by omega⟩
  let ic : Fin G.card := ⟨k, by omega⟩
  let id : Fin G.card := ⟨k + 1, by omega⟩
  let a := G.orderEmbOfFin rfl ia
  let b := G.orderEmbOfFin rfl ib
  let c := G.orderEmbOfFin rfl ic
  let d := G.orderEmbOfFin rfl id
  have haTop : a ∈ initialSegment G (k - 1) := by
    rw [show a = G.orderEmbOfFin rfl ia from rfl,
      initialSegment_orderEmbOfFin_mem_iff]
    change k - 2 < k - 1
    omega
  have haPrev : a ∉ initialSegment G (k - 2) := by
    rw [show a = G.orderEmbOfFin rfl ia from rfl,
      initialSegment_orderEmbOfFin_mem_iff]
    change ¬ k - 2 < k - 2
    omega
  have hbTop : b ∈ initialSegment G k := by
    rw [show b = G.orderEmbOfFin rfl ib from rfl,
      initialSegment_orderEmbOfFin_mem_iff]
    change k - 1 < k
    omega
  have hbPrev : b ∉ initialSegment G (k - 1) := by
    rw [show b = G.orderEmbOfFin rfl ib from rfl,
      initialSegment_orderEmbOfFin_mem_iff]
    change ¬ k - 1 < k - 1
    omega
  have hcTop : c ∈ initialSegment G (k + 1) := by
    rw [show c = G.orderEmbOfFin rfl ic from rfl,
      initialSegment_orderEmbOfFin_mem_iff]
    change k < k + 1
    omega
  have hcPrev : c ∉ initialSegment G k := by
    rw [show c = G.orderEmbOfFin rfl ic from rfl,
      initialSegment_orderEmbOfFin_mem_iff]
    change ¬ k < k
    omega
  have hdTop : d ∈ initialSegment G (k + 2) := by
    rw [show d = G.orderEmbOfFin rfl id from rfl,
      initialSegment_orderEmbOfFin_mem_iff]
    change k + 1 < k + 2
    omega
  have hdPrev : d ∉ initialSegment G (k + 1) := by
    rw [show d = G.orderEmbOfFin rfl id from rfl,
      initialSegment_orderEmbOfFin_mem_iff]
    change ¬ k + 1 < k + 1
    omega
  have hab : a < b := by
    apply (G.orderEmbOfFin rfl).lt_iff_lt.mpr
    change k - 2 < k - 1
    omega
  have hbc : b < c := by
    apply (G.orderEmbOfFin rfl).lt_iff_lt.mpr
    change k - 1 < k
    omega
  have hcd : c < d := by
    apply (G.orderEmbOfFin rfl).lt_iff_lt.mpr
    change k < k + 1
    omega
  refine ⟨a, b, c, d, ?_, ?_, ?_, ?_, hab, hbc, hcd⟩
  · exact groundPosition_eq_singleton_of_top (by omega) (by omega) haTop haPrev
  · exact groundPosition_eq_singleton_of_top (by omega) (by omega) hbTop hbPrev
  · exact groundPosition_eq_singleton_of_top (by omega) (by omega) hcTop hcPrev
  · exact groundPosition_eq_singleton_of_top (by omega) hG hdTop hdPrev

private theorem routes_coordinate_forms (G : Finset α) {k : ℕ}
    (hk : 2 ≤ k) (hG : k + 2 ≤ G.card) :
    ∃ (C : Finset α) (a b c d : α),
      C = initialSegment G (k - 2) ∧ C.card = k - 2 ∧
      a < b ∧ b < c ∧ c < d ∧
      a ∉ C ∧ b ∉ C ∧ c ∉ C ∧ d ∉ C ∧
      initialSegment G k = insert a (insert b C) ∧
      secondInitialSegment G k = insert a (insert c C) ∧
      directXP G k = insert a (insert d C) ∧
      directXQ G k = insert b (insert c C) ∧
      directXJ G k = insert b (insert d C) := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hbc, hcd⟩ :=
    routes_coordinate_data G hk hG
  let C := initialSegment G (k - 2)
  have hCcard : C.card = k - 2 := card_initialSegment_of_le (by omega)
  have step (p : ℕ) :
      initialSegment G p = initialSegment G (p - 1) ∪ groundPosition G p := by
    rw [groundPosition]
    apply Finset.Subset.antisymm
    · intro x hx
      by_cases hprev : x ∈ initialSegment G (p - 1)
      · exact Finset.mem_union_left _ hprev
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hprev⟩)
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact initialSegment_mono G (Nat.sub_le p 1) hx
      · exact (Finset.mem_sdiff.mp hx).1
  have hKpred : initialSegment G (k - 1) = insert a C := by
    rw [step (k - 1), show k - 1 - 1 = k - 2 by omega, ha]
    simp [C, Finset.union_comm]
  have hK : initialSegment G k = insert a (insert b C) := by
    rw [step k, hKpred, hb]
    ext x
    simp [or_assoc, or_left_comm, or_comm]
  have hKsucc : initialSegment G (k + 1) = insert c (insert a (insert b C)) := by
    rw [step (k + 1), show k + 1 - 1 = k by omega, hK, hc]
    ext x
    simp [or_assoc, or_left_comm, or_comm]
  have haC : a ∉ C := by
    have haPos : a ∈ groundPosition G (k - 1) := by simp [ha]
    exact (Finset.mem_sdiff.mp haPos).2
  have hbKpred : b ∉ initialSegment G (k - 1) := by
    have hbPos : b ∈ groundPosition G k := by simp [hb]
    exact (Finset.mem_sdiff.mp hbPos).2
  have hcK : c ∉ initialSegment G k := by
    have hcPos : c ∈ groundPosition G (k + 1) := by simp [hc]
    exact (Finset.mem_sdiff.mp hcPos).2
  have hdKsucc : d ∉ initialSegment G (k + 1) := by
    have hdPos : d ∈ groundPosition G (k + 2) := by simp [hd]
    exact (Finset.mem_sdiff.mp hdPos).2
  have hbC : b ∉ C := fun h => hbKpred (hKpred.symm ▸ Finset.mem_insert_of_mem h)
  have hcC : c ∉ C := fun h => hcK (hK.symm ▸ Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem h))
  have hdC : d ∉ C := fun h => hdKsucc (hKsucc.symm ▸ Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
  have hM : secondInitialSegment G k = insert a (insert c C) := by
    rw [secondInitialSegment]
    have hpos : initialSegment G (k + 1) \ initialSegment G k = {c} := by
      rw [← hc, groundPosition, show k + 1 - 1 = k by omega]
    rw [hKpred, hpos]
    ext x
    simp [or_assoc, or_left_comm, or_comm]
  have hXP : directXP G k = insert a (insert d C) := by
    rw [directXP, hKpred, hd]
    ext x
    simp [or_assoc, or_left_comm, or_comm]
  have hXQ : directXQ G k = insert b (insert c C) := by
    rw [directXQ, initialSegment_succ_sdiff_position_pred G hk, hb, hc]
    ext x
    simp [C, or_assoc, or_left_comm, or_comm]
  have hXJ : directXJ G k = insert b (insert d C) := by
    rw [directXJ, hb, hd]
    ext x
    simp [C, or_assoc, or_left_comm, or_comm]
  exact ⟨C, a, b, c, d, rfl, hCcard, hab, hbc, hcd,
    haC, hbC, hcC, hdC, hK, hM, hXP, hXQ, hXJ⟩

private theorem routes_point_le_of_notMem_initial
    (G : Finset α) {j : ℕ} (hj : j < G.card)
    (d : α) (hd : d = G.orderEmbOfFin rfl ⟨j, hj⟩)
    {x : α} (hxG : x ∈ G) (hx : x ∉ initialSegment G j) : d ≤ x := by
  let q : Fin G.card := (G.orderIsoOfFin rfl).symm ⟨x, hxG⟩
  have hqx : G.orderEmbOfFin rfl q = x := by
    exact congrArg Subtype.val ((G.orderIsoOfFin rfl).apply_symm_apply ⟨x, hxG⟩)
  have hjq : j ≤ (q : ℕ) := by
    by_contra h
    have hqj : (q : ℕ) < j := by omega
    apply hx
    rw [← hqx, initialSegment_orderEmbOfFin_mem_iff]
    exact hqj
  rw [hd, ← hqx]
  exact (G.orderEmbOfFin rfl).monotone hjq

private theorem routes_le_last_of_mem_initial
    (G : Finset α) {j : ℕ} (hj : 1 ≤ j) (hjG : j ≤ G.card)
    (a : α) (ha : a = G.orderEmbOfFin rfl ⟨j - 1, by omega⟩)
    {i : α} (hi : i ∈ initialSegment G j) : i ≤ a := by
  have hiG : i ∈ G := initialSegment_subset G j hi
  let q : Fin G.card := (G.orderIsoOfFin rfl).symm ⟨i, hiG⟩
  have hqi : G.orderEmbOfFin rfl q = i := by
    exact congrArg Subtype.val ((G.orderIsoOfFin rfl).apply_symm_apply ⟨i, hiG⟩)
  have hqj : (q : ℕ) < j := by
    rw [← hqi, initialSegment_orderEmbOfFin_mem_iff] at hi
    exact hi
  rw [ha, ← hqi]
  apply (G.orderEmbOfFin rfl).monotone
  change (q : ℕ) ≤ j - 1
  omega

private theorem routes_mem_XP_of_far
    {F : Finset (Finset α)} {k : ℕ} (hF : IsShifted F k)
    (hk : 2 ≤ k) (hground : k + 2 ≤ (usedGround F).card)
    {X : Finset α} (hXF : X ∈ F) {x : α} (hxX : x ∈ X)
    (hxU : x ∉ initialSegment (usedGround F) (k + 1)) :
    directXP (usedGround F) k ∈ F := by
  let G := usedGround F
  let C := initialSegment G (k - 1)
  have hgroundG : k + 2 ≤ G.card := by simpa [G] using hground
  change x ∉ initialSegment G (k + 1) at hxU
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hbc, hcd⟩ :=
    routes_coordinate_data G hk hgroundG
  have hxG : x ∈ G := routes_mem_usedGround hXF hxX
  have hxC : x ∉ C := fun h => hxU (initialSegment_mono G (by omega) h)
  have hCcard : C.card = k - 1 := card_initialSegment_of_le (by omega)
  have hXcard : X.card = k := hF.2.1 X hXF
  have hEraseCard : (X.erase x).card = k - 1 := by
    rw [Finset.card_erase_of_mem hxX, hXcard]
  have hCX : GaleLE C (X.erase x) := by
    apply galeLE_of_card_eq_of_lowerClosed
    · exact hCcard.trans hEraseCard.symm
    · exact routes_initialSegment_ambient_lowerClosed hF
  have hInsertX : insert x C ∈ F := by
    have hGale : GaleLE (insert x C) X := by
      rw [← Finset.insert_erase hxX]
      exact routes_galeLE_insert_same hxC (Finset.notMem_erase x X) hCX
    exact ((isShifted_iff_isGaleIdeal F k).mp hF).2.2 X hXF _ (by
      rw [Finset.card_insert_of_notMem hxC, hCcard]
      omega) hGale
  have hdG : d ∈ G := by
    have : d ∈ groundPosition G (k + 2) := by simp [hd]
    exact initialSegment_subset G (k + 2) (Finset.mem_sdiff.mp this).1
  have hdU : d ∉ initialSegment G (k + 1) := by
    have : d ∈ groundPosition G (k + 2) := by simp [hd]
    exact (Finset.mem_sdiff.mp this).2
  have hdC : d ∉ C := fun h => hdU (initialSegment_mono G (by omega) h)
  have hdLe : d ≤ x := by
    let id : Fin G.card := ⟨k + 1, by omega⟩
    have hdEnum : d = G.orderEmbOfFin rfl id := by
      have hidmem : G.orderEmbOfFin rfl id ∈ groundPosition G (k + 2) := by
        rw [groundPosition]
        simp only [Finset.mem_sdiff]
        constructor
        · rw [initialSegment_orderEmbOfFin_mem_iff]
          change k + 1 < k + 2
          omega
        · rw [initialSegment_orderEmbOfFin_mem_iff]
          change ¬ k + 1 < k + 1
          omega
      have : G.orderEmbOfFin rfl id = d := by simpa [hd] using hidmem
      exact this.symm
    exact routes_point_le_of_notMem_initial G (by omega) d hdEnum hxG hxU
  have hdSet : insert d C ∈ F := by
    by_cases hdx : d = x
    · simpa [hdx] using hInsertX
    · exact outerArm_down_closed hF hInsertX hxC hdC (lt_of_le_of_ne hdLe hdx)
  simpa [directXP, G, C, hd, Finset.union_comm] using hdSet

private theorem routes_mem_XQ_of_missing
    {F : Finset (Finset α)} {k : ℕ} (hF : IsShifted F k)
    (hk : 2 ≤ k) (hground : k + 2 ≤ (usedGround F).card)
    {X : Finset α} (hXF : X ∈ F) {i : α}
    (hiC : i ∈ initialSegment (usedGround F) (k - 1)) (hiX : i ∉ X) :
    directXQ (usedGround F) k ∈ F := by
  let G := usedGround F
  let C := initialSegment G (k - 1)
  let U := initialSegment G (k + 1)
  have hgroundG : k + 2 ≤ G.card := by simpa [G] using hground
  change i ∈ C at hiC
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hbc, hcd⟩ :=
    routes_coordinate_data G hk hgroundG
  have hiU : i ∈ U := initialSegment_mono G (by omega) hiC
  have hUcard : U.card = k + 1 := card_initialSegment_of_le (by omega)
  have hAcard : (U.erase i).card = k := by
    rw [Finset.card_erase_of_mem hiU, hUcard]
    omega
  have hXcard : X.card = k := hF.2.1 X hXF
  have hclosed : ∀ j ∈ U.erase i, ∀ y, y < j → y ≠ i → y ∈ U.erase i := by
    intro j hj y hyj hyi
    exact Finset.mem_erase.mpr ⟨hyi,
      routes_initialSegment_ambient_lowerClosed hF j (Finset.mem_of_mem_erase hj) y hyj⟩
  have hUX : GaleLE (U.erase i) X := by
    intro x
    by_cases hAhi : ((U.erase i).filter fun a => x ≤ a).Nonempty
    · obtain ⟨j, hj⟩ := hAhi
      have hjA : j ∈ U.erase i := (Finset.mem_filter.mp hj).1
      have hxj : x ≤ j := (Finset.mem_filter.mp hj).2
      have hlowSubset : (X.filter fun b => b < x) ⊆
          ((U.erase i).filter fun a => a < x) := by
        intro y hy
        simp only [Finset.mem_filter] at hy ⊢
        exact ⟨hclosed j hjA y (hy.2.trans_le hxj) (fun hyi => hiX (hyi ▸ hy.1)), hy.2⟩
      have hlowcard := Finset.card_le_card hlowSubset
      have hpartA :
          ((U.erase i).filter fun a => x ≤ a).card +
            ((U.erase i).filter fun a => a < x).card = (U.erase i).card := by
        simpa [not_le] using
          (Finset.card_filter_add_card_filter_not
            (s := U.erase i) (p := fun a => x ≤ a))
      have hpartB :
          (X.filter fun b => x ≤ b).card + (X.filter fun b => b < x).card = X.card := by
        simpa [not_le] using
          (Finset.card_filter_add_card_filter_not (s := X) (p := fun b => x ≤ b))
      omega
    · have hz : ((U.erase i).filter fun a => x ≤ a).card = 0 :=
        Finset.not_nonempty_iff_eq_empty.mp hAhi ▸ rfl
      omega
  have hUiF : U.erase i ∈ F :=
    ((isShifted_iff_isGaleIdeal F k).mp hF).2.2 X hXF _ hAcard hUX
  have haC : a ∈ C := by
    have : a ∈ groundPosition G (k - 1) := by simp [ha]
    exact (Finset.mem_sdiff.mp this).1
  have haU : a ∈ U := initialSegment_mono G (by omega) haC
  have hia : i ≤ a := by
    let ia : Fin G.card := ⟨k - 2, by omega⟩
    have haEnum : a = G.orderEmbOfFin rfl ia := by
      have hiamem : G.orderEmbOfFin rfl ia ∈ groundPosition G (k - 1) := by
        rw [groundPosition]
        simp only [Finset.mem_sdiff]
        constructor
        · rw [initialSegment_orderEmbOfFin_mem_iff]
          change k - 2 < k - 1
          omega
        · rw [initialSegment_orderEmbOfFin_mem_iff]
          change ¬ k - 2 < k - 2
          omega
      have : G.orderEmbOfFin rfl ia = a := by simpa [ha] using hiamem
      exact this.symm
    exact routes_le_last_of_mem_initial G (by omega)
      (show k - 1 ≤ G.card by omega) a haEnum hiC
  have hUaF : U.erase a ∈ F := by
    by_cases hiaEq : i = a
    · simpa [hiaEq] using hUiF
    · exact innerArm_up_closed hF hUiF hiU haU (lt_of_le_of_ne hia hiaEq)
  simpa [directXQ, G, U, ha, Finset.sdiff_singleton_eq_erase] using hUaF

private theorem routes_eq_bottom_of_between
    {X I M C U : Finset α} {k : ℕ}
    (hXcard : X.card = k) (hIcard : I.card = k) (hMcard : M.card = k)
    (hUcard : U.card = k + 1) (hInter : I ∩ M = C) (hUnion : I ∪ M = U)
    (hCX : C ⊆ X) (hXU : X ⊆ U) : X = I ∨ X = M := by
  by_contra hnone
  push Not at hnone
  have hnIX : ¬ I ⊆ X := by
    intro hsub
    exact hnone.1 (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hnMX : ¬ M ⊆ X := by
    intro hsub
    exact hnone.2 (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  obtain ⟨p, hpI, hpX⟩ := Finset.not_subset.mp hnIX
  obtain ⟨q, hqM, hqX⟩ := Finset.not_subset.mp hnMX
  have hpq : p ≠ q := by
    intro hpq
    subst q
    have hpC : p ∈ C := by
      rw [← hInter]
      exact Finset.mem_inter.mpr ⟨hpI, hqM⟩
    exact hpX (hCX hpC)
  have hpair : ({p, q} : Finset α) ⊆ U \ X := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_sdiff.mpr
        ⟨hUnion ▸ Finset.mem_union_left M hpI, hpX⟩
    · have hzq : z = q := by simpa using hz
      subst z
      exact Finset.mem_sdiff.mpr
        ⟨hUnion ▸ Finset.mem_union_right I hqM, hqX⟩
  have htwo : 2 ≤ (U \ X).card := by
    have := Finset.card_le_card hpair
    simpa [hpq] using this
  have hone : (U \ X).card = 1 := by
    rw [Finset.card_sdiff_of_subset hXU, hUcard, hXcard]
    omega
  omega

private theorem routes_adj_of_common_core
    {F : Finset (Finset α)} {k : ℕ} (hF : IsShifted F k)
    {C X Y : Finset α} (hk : 1 ≤ k) (hCcard : C.card = k - 1)
    (hCX : C ⊆ X) (hCY : C ⊆ Y) (hXF : X ∈ F) (hYF : Y ∈ F)
    (hXY : X ≠ Y) :
    (exchangeGraph F).Adj ⟨X, hXF⟩ ⟨Y, hYF⟩ := by
  have hcard : X.card = Y.card :=
    (hF.2.1 X hXF).trans (hF.2.1 Y hYF).symm
  have hnonempty : (X \ Y).Nonempty := Finset.sdiff_nonempty.mpr (by
    intro hsub
    exact hXY (Finset.eq_of_subset_of_card_le hsub hcard.ge))
  have hsub : X \ Y ⊆ X \ C := by
    intro z hz
    exact Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hz).1, fun hzC => (Finset.mem_sdiff.mp hz).2 (hCY hzC)⟩
  have hXCcard : (X \ C).card = 1 := by
    rw [Finset.card_sdiff_of_subset hCX, hF.2.1 X hXF, hCcard]
    omega
  have hone : (X \ Y).card = 1 := by
    have hpos := Finset.one_le_card.mpr hnonempty
    have hle := Finset.card_le_card hsub
    omega
  simp only [exchangeGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun h => hXY (congrArg Subtype.val h),
    Or.inl ((card_symmDiff_eq_two_iff hcard).mpr hone)⟩

private theorem routes_not_adj_of_two_witnesses
    {F : Finset (Finset α)} {k : ℕ} (hF : IsShifted F k)
    {X Y : Finset α} (hXF : X ∈ F) (hYF : Y ∈ F) {x i : α}
    (hxi : x ≠ i) (hxX : x ∈ X) (hxY : x ∉ Y)
    (hiX : i ∈ X) (hiY : i ∉ Y) :
    ¬(exchangeGraph F).Adj ⟨X, hXF⟩ ⟨Y, hYF⟩ := by
  have hpair : ({x, i} : Finset α) ⊆ X \ Y := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_sdiff.mpr ⟨hxX, hxY⟩
    · have hzi : z = i := by simpa using hz
      subst z
      exact Finset.mem_sdiff.mpr ⟨hiX, hiY⟩
  have htwo : 2 ≤ (X \ Y).card := by
    have := Finset.card_le_card hpair
    simpa [hxi] using this
  intro hAdj
  have hcard : X.card = Y.card :=
    (hF.2.1 X hXF).trans (hF.2.1 Y hYF).symm
  have hone : (X \ Y).card = 1 := by
    apply (card_symmDiff_eq_two_iff hcard).mp
    simp only [exchangeGraph, SimpleGraph.fromRel_adj] at hAdj
    rcases hAdj.2 with h | h
    · exact h
    · simpa [symmDiff_comm] using h
  omega

private theorem routes_cliqueSum_not_complete
    {V : Type*} {G : SimpleGraph V} {u v : V} (hbad : G.IsCliqueSum u v) :
    ∃ a b : V, a ≠ b ∧ ¬G.Adj a b := by
  rcases hbad with ⟨_huv, _hu, _hv, side,
    ⟨a, hau, hav, ha⟩, ⟨b, hbu, hbv, hb⟩, hside⟩
  have hab : a ≠ b := by
    intro h
    subst b
    simp_all
  refine ⟨a, b, hab, ?_⟩
  intro hadj
  have hs := (hside a b hau hav hbu hbv hab).mp hadj
  simp_all

private theorem routes_cliqueSum_no_induced_four
    {V : Type*} {G : SimpleGraph V} {u v A B C D : V}
    (hbad : G.IsCliqueSum u v)
    (hABne : A ≠ B) (hACne : A ≠ C) (hADne : A ≠ D)
    (hBCne : B ≠ C) (hBDne : B ≠ D) (hCDne : C ≠ D)
    (hAB : G.Adj A B) (hBC : G.Adj B C) (hCD : G.Adj C D) (hDA : G.Adj D A)
    (hnAC : ¬G.Adj A C) (hnBD : ¬G.Adj B D) : False := by
  rcases hbad with ⟨_huv, hu, hv, side, _htrue, _hfalse, hside⟩
  have hAu : A ≠ u := by
    intro h
    apply hnAC
    rw [h]
    exact hu C (by
      intro hC
      exact hACne (h.trans hC.symm))
  have hAv : A ≠ v := by
    intro h
    apply hnAC
    rw [h]
    exact hv C (by
      intro hC
      exact hACne (h.trans hC.symm))
  have hCu : C ≠ u := by
    intro h
    apply hnAC
    rw [h]
    exact (hu A (by
      intro hA
      exact hACne (hA.trans h.symm))).symm
  have hCv : C ≠ v := by
    intro h
    apply hnAC
    rw [h]
    exact (hv A (by
      intro hA
      exact hACne (hA.trans h.symm))).symm
  have hBu : B ≠ u := by
    intro h
    apply hnBD
    rw [h]
    exact hu D (by
      intro hD
      exact hBDne (h.trans hD.symm))
  have hBv : B ≠ v := by
    intro h
    apply hnBD
    rw [h]
    exact hv D (by
      intro hD
      exact hBDne (h.trans hD.symm))
  have hABside : side A = side B :=
    (hside A B hAu hAv hBu hBv hABne).mp hAB
  have hBCside : side B = side C :=
    (hside B C hBu hBv hCu hCv hBCne).mp hBC
  apply hnAC
  exact (hside A C hAu hAv hCu hCv hACne).mpr (hABside.trans hBCside)

/-! ## Corollary 7.3 by the printed first-arm-member argument -/

set_option maxHeartbeats 2000000 in
/-- **Corollary 7.3, printed route.** Every shifted family with at least three members contains a
triangle: a third member forces `directXP` or `directXQ`, and that first arm member joins the two
Gale-bottom members. -/
theorem exchangeGraph_not_bipartite_of_three_le_direct
    {F : Finset (Finset α)} {κ : ℕ} (hF : IsShifted F κ) (h3 : 3 ≤ F.card) :
    (∃ A B C : ExchangeV F,
      A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
      (exchangeGraph F).Adj A B ∧ (exchangeGraph F).Adj A C ∧
      (exchangeGraph F).Adj B C) ∧
    ¬(exchangeGraph F).IsBipartite := by
  classical
  have h2 : 2 ≤ F.card := by omega
  obtain ⟨m₁, m₂, hm₁, hm₂, hm₁m₂⟩ := exists_adjacent_gale_bottom_pair hF h2
  have hm₁m₂ne : m₁ ≠ m₂ := hm₂.2.1.symm
  have hpairSub : ({m₁, m₂} : Finset (Finset α)) ⊆ F := by
    intro X hX
    rcases Finset.mem_insert.mp hX with rfl | hX
    · exact hm₁.1
    · have : X = m₂ := by simpa using hX
      exact this ▸ hm₂.1
  have hnsub : ¬F ⊆ ({m₁, m₂} : Finset (Finset α)) := by
    intro hsub
    have hle := Finset.card_le_card hsub
    simpa [hm₁m₂ne] using (h3.trans hle)
  obtain ⟨W, hWF, hWpair⟩ := Finset.not_subset.mp hnsub
  have hWm₁ : W ≠ m₁ := by
    intro h
    apply hWpair
    simp [h]
  have hWm₂ : W ≠ m₂ := by
    intro h
    apply hWpair
    simp [h]
  let G := usedGround F
  let I := initialSegment G κ
  let M := secondInitialSegment G κ
  have hm₁eq : m₁ = I := galeLeast_eq_initialSegment hF hm₁
  have hm₂eq : m₂ = M := galeSecondLeast_eq_secondInitialSegment hF h2 hm₁ hm₂
  have hIF : I ∈ F := hm₁eq ▸ hm₁.1
  have hMF : M ∈ F := hm₂eq ▸ hm₂.1
  have hWI : W ≠ I := fun h => hWm₁ (h.trans hm₁eq.symm)
  have hWM : W ≠ M := fun h => hWm₂ (h.trans hm₂eq.symm)
  let IV : ExchangeV F := ⟨I, hIF⟩
  let MV : ExchangeV F := ⟨M, hMF⟩
  have hIM : (exchangeGraph F).Adj IV MV := by
    simpa [IV, MV, hm₁eq, hm₂eq] using hm₁m₂
  have htriangle : ∃ A B C : ExchangeV F,
      A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
      (exchangeGraph F).Adj A B ∧ (exchangeGraph F).Adj A C ∧
      (exchangeGraph F).Adj B C := by
    by_cases hk : 2 ≤ κ
    · by_cases hground : κ + 2 ≤ G.card
      · let C₀ := initialSegment G (κ - 1)
        let U := initialSegment G (κ + 1)
        have hWcard : W.card = κ := hF.2.1 W hWF
        have hIcard : I.card = κ := by
          change (initialSegment G κ).card = κ
          exact card_initialSegment_of_le (by omega)
        have hMcard : M.card = κ := by simpa [M] using hF.2.1 M hMF
        have hUcard : U.card = κ + 1 := card_initialSegment_of_le (by omega)
        have hInter : I ∩ M = C₀ := by
          change initialSegment G κ ∩ secondInitialSegment G κ = initialSegment G (κ - 1)
          exact initialSegment_inter_secondInitialSegment G κ
        have hUnion : I ∪ M = U := by
          change initialSegment G κ ∪ secondInitialSegment G κ = initialSegment G (κ + 1)
          exact initialSegment_union_secondInitialSegment G κ
        by_cases hWU : W ⊆ U
        · have hnCW : ¬C₀ ⊆ W := by
            intro hCW
            rcases routes_eq_bottom_of_between hWcard hIcard hMcard hUcard
                hInter hUnion hCW hWU with h | h
            · exact hWI h
            · exact hWM h
          obtain ⟨i, hiC, hiW⟩ := Finset.not_subset.mp hnCW
          have hXQ : directXQ G κ ∈ F :=
            routes_mem_XQ_of_missing hF hk (by simpa [G] using hground) hWF hiC hiW
          obtain ⟨C, a, b, c, d, hCG, hCcard, hab, hbc, hcd,
              haC, hbC, hcC, hdC, hIform, hMform, hXPform, hXQform, hXJform⟩ :=
            routes_coordinate_forms G hk hground
          let QV : ExchangeV F := ⟨directXQ G κ, hXQ⟩
          have hIQne : I ≠ directXQ G κ := by
            change initialSegment G κ ≠ directXQ G κ
            rw [hIform, hXQform]
            intro h
            have haLeft : a ∈ insert a (insert b C) := by simp
            have haRight : a ∉ insert b (insert c C) := by
              simp [hab.ne, (hab.trans hbc).ne, haC]
            exact haRight (h ▸ haLeft)
          have hMQne : M ≠ directXQ G κ := by
            change secondInitialSegment G κ ≠ directXQ G κ
            rw [hMform, hXQform]
            intro h
            have haLeft : a ∈ insert a (insert c C) := by simp
            have haRight : a ∉ insert b (insert c C) := by
              simp [hab.ne, (hab.trans hbc).ne, haC]
            exact haRight (h ▸ haLeft)
          have hIQ : (exchangeGraph F).Adj IV QV := by
            have hCoreCard : (insert b C).card = κ - 1 := by
              rw [Finset.card_insert_of_notMem hbC, hCcard]
              omega
            apply routes_adj_of_common_core hF (by omega) hCoreCard
                (C := insert b C)
            · change insert b C ⊆ initialSegment G κ
              rw [hIform]
              intro z hz
              simp only [Finset.mem_insert] at hz ⊢
              aesop
            · change insert b C ⊆ directXQ G κ
              rw [hXQform]
              intro z hz
              simp only [Finset.mem_insert] at hz ⊢
              aesop
            · exact hIQne
          have hMQ : (exchangeGraph F).Adj MV QV := by
            have hCoreCard : (insert c C).card = κ - 1 := by
              rw [Finset.card_insert_of_notMem hcC, hCcard]
              omega
            apply routes_adj_of_common_core hF (by omega) hCoreCard
                (C := insert c C)
            · change insert c C ⊆ secondInitialSegment G κ
              rw [hMform]
              intro z hz
              simp only [Finset.mem_insert] at hz ⊢
              aesop
            · change insert c C ⊆ directXQ G κ
              rw [hXQform]
              intro z hz
              simp only [Finset.mem_insert] at hz ⊢
              aesop
            · exact hMQne
          exact ⟨IV, MV, QV, hIM.ne, hIQ.ne, hMQ.ne, hIM, hIQ, hMQ⟩
        · obtain ⟨x, hxW, hxU⟩ := Finset.not_subset.mp hWU
          have hXP : directXP G κ ∈ F :=
            routes_mem_XP_of_far hF hk (by simpa [G] using hground) hWF hxW hxU
          obtain ⟨C, a, b, c, d, hCG, hCcard, hab, hbc, hcd,
              haC, hbC, hcC, hdC, hIform, hMform, hXPform, hXQform, hXJform⟩ :=
            routes_coordinate_forms G hk hground
          let PV : ExchangeV F := ⟨directXP G κ, hXP⟩
          have hIPne : I ≠ directXP G κ := by
            change initialSegment G κ ≠ directXP G κ
            rw [hIform, hXPform]
            intro h
            have hbLeft : b ∈ insert a (insert b C) := by simp
            have hbRight : b ∉ insert a (insert d C) := by
              simp [hab.ne', (hbc.trans hcd).ne, hbC]
            exact hbRight (h ▸ hbLeft)
          have hMPne : M ≠ directXP G κ := by
            change secondInitialSegment G κ ≠ directXP G κ
            rw [hMform, hXPform]
            intro h
            have hcLeft : c ∈ insert a (insert c C) := by simp
            have hcRight : c ∉ insert a (insert d C) := by
              simp [(hab.trans hbc).ne', hcd.ne, hcC]
            exact hcRight (h ▸ hcLeft)
          have hIP : (exchangeGraph F).Adj IV PV := by
            have hCoreCard : (insert a C).card = κ - 1 := by
              rw [Finset.card_insert_of_notMem haC, hCcard]
              omega
            apply routes_adj_of_common_core hF (by omega) hCoreCard
                (C := insert a C)
            · change insert a C ⊆ initialSegment G κ
              rw [hIform]
              intro z hz
              simp only [Finset.mem_insert] at hz ⊢
              aesop
            · change insert a C ⊆ directXP G κ
              rw [hXPform]
              intro z hz
              simp only [Finset.mem_insert] at hz ⊢
              aesop
            · exact hIPne
          have hMP : (exchangeGraph F).Adj MV PV := by
            have hCoreCard : (insert a C).card = κ - 1 := by
              rw [Finset.card_insert_of_notMem haC, hCcard]
              omega
            apply routes_adj_of_common_core hF (by omega) hCoreCard
                (C := insert a C)
            · change insert a C ⊆ secondInitialSegment G κ
              rw [hMform]
              intro z hz
              simp only [Finset.mem_insert] at hz ⊢
              aesop
            · change insert a C ⊆ directXP G κ
              rw [hXPform]
              intro z hz
              simp only [Finset.mem_insert] at hz ⊢
              aesop
            · exact hMPne
          exact ⟨IV, MV, PV, hIM.ne, hIP.ne, hMP.ne, hIM, hIP, hMP⟩
      · have hcomplete := routes_complete_of_small_ground hF
          (Or.inr (by simpa [G] using (show G.card ≤ κ + 1 by omega)))
        let WV : ExchangeV F := ⟨W, hWF⟩
        have hIW : IV ≠ WV := fun h => hWI (congrArg Subtype.val h).symm
        have hMW : MV ≠ WV := fun h => hWM (congrArg Subtype.val h).symm
        exact ⟨IV, MV, WV, hIM.ne, hIW, hMW,
          hIM, hcomplete IV WV hIW, hcomplete MV WV hMW⟩
    · have hκsmall : κ ≤ 1 := by omega
      have hcomplete := routes_complete_of_small_ground hF (Or.inl hκsmall)
      let WV : ExchangeV F := ⟨W, hWF⟩
      have hIW : IV ≠ WV := fun h => hWI (congrArg Subtype.val h).symm
      have hMW : MV ≠ WV := fun h => hWM (congrArg Subtype.val h).symm
      exact ⟨IV, MV, WV, hIM.ne, hIW, hMW,
        hIM, hcomplete IV WV hIW, hcomplete MV WV hMW⟩
  refine ⟨htriangle, ?_⟩
  rintro ⟨coloring⟩
  obtain ⟨A, B, C, hABne, hACne, hBCne, hAB, hAC, hBC⟩ := htriangle
  have hcAB : coloring A ≠ coloring B := coloring.valid hAB
  have hcAC : coloring A ≠ coloring C := coloring.valid hAC
  have hcBC : coloring B ≠ coloring C := coloring.valid hBC
  let S : Finset (Fin 2) := {coloring A, coloring B, coloring C}
  have hScard : S.card = 3 := by simp [S, hcAB, hcAC, hcBC]
  have hle := Finset.card_le_card (Finset.subset_univ S)
  rw [hScard, Finset.card_univ] at hle
  norm_num at hle

/-! ## Theorem 7.6 converse by the printed induced four-cycle -/

set_option maxHeartbeats 2000000 in
/-- **Theorem 7.6, converse direction, printed route.** A shifted clique-sum is a coordinate
`yFamily`.  Small ranks and small used grounds are discharged because their exchange graphs are
complete; in the remaining case `threeKinds_direct` reduces the proof to excluding `directXJ`,
which is done by the printed induced four-cycle `ac-ad-bd-bc-ac`. -/
theorem shifted_cliqueSum_is_yFamily_direct
    {F : Finset (Finset α)} {k : ℕ} (hF : IsShifted F k)
    {u v : ExchangeV F} (hbad : IsCliqueSum F u v) :
    ∃ r s : α,
      r ∈ usedGround F ∧ r ∉ initialSegment (usedGround F) (k + 1) ∧
      s ∈ initialSegment (usedGround F) (k - 1) ∧
      F = yFamily (usedGround F) k r s := by
  classical
  obtain ⟨N₁, N₂, hNne, hNnonadj⟩ := routes_cliqueSum_not_complete hbad
  have hk : 2 ≤ k := by
    by_contra h
    have hsmall : k ≤ 1 := by omega
    exact hNnonadj (routes_complete_of_small_ground hF (Or.inl hsmall) N₁ N₂ hNne)
  have hground : k + 2 ≤ (usedGround F).card := by
    by_contra h
    have hsmall : (usedGround F).card ≤ k + 1 := by omega
    exact hNnonadj (routes_complete_of_small_ground hF (Or.inr hsmall) N₁ N₂ hNne)
  rcases threeKinds_direct hF hk hground with hcomplete | hy | hj
  · exact (hNnonadj (hcomplete.2 N₁ N₂ hNne)).elim
  · rcases hy with ⟨_hXP, _hXQ, _hXJ, r, s, hrG, hrU, hsC, hclass⟩
    exact ⟨r, s, hrG, hrU, hsC, hclass⟩
  · rcases hj with ⟨hXP, hXQ, hXJ, _hnotY, _hnotComplete⟩
    let G := usedGround F
    obtain ⟨C, a, b, c, d, hCG, hCcard, hab, hbc, hcd,
        haC, hbC, hcC, hdC, hIform, hMform, hXPform, hXQform, hXJform⟩ :=
      routes_coordinate_forms G hk (by simpa [G] using hground)
    have htwo : 2 ≤ F.card := by
      have huvVal : u.val ≠ v.val := fun h => hbad.1 (Subtype.ext h)
      have hsub : ({u.val, v.val} : Finset (Finset α)) ⊆ F := by
        intro X hX
        rcases Finset.mem_insert.mp hX with rfl | hX
        · exact u.prop
        · have : X = v.val := by simpa using hX
          exact this ▸ v.prop
      have hle := Finset.card_le_card hsub
      simpa [huvVal] using hle
    obtain ⟨m₁, m₂, hm₁, hm₂, _hm₁m₂⟩ := exists_adjacent_gale_bottom_pair hF htwo
    have hm₂form : m₂ = secondInitialSegment G k := by
      simpa [G] using galeSecondLeast_eq_secondInitialSegment hF htwo hm₁ hm₂
    have hM : secondInitialSegment G k ∈ F := hm₂form ▸ hm₂.1
    let AC := secondInitialSegment G k
    let AD := directXP G k
    let BD := directXJ G k
    let BC := directXQ G k
    let acV : ExchangeV F := ⟨AC, hM⟩
    let adV : ExchangeV F := ⟨AD, hXP⟩
    let bdV : ExchangeV F := ⟨BD, hXJ⟩
    let bcV : ExchangeV F := ⟨BC, hXQ⟩
    have hACform : AC = insert a (insert c C) := by simpa [AC] using hMform
    have hADform : AD = insert a (insert d C) := by simpa [AD] using hXPform
    have hBDform : BD = insert b (insert d C) := by simpa [BD] using hXJform
    have hBCform : BC = insert b (insert c C) := by simpa [BC] using hXQform
    have hACADne : AC ≠ AD := by
      rw [hACform, hADform]
      intro h
      have hcLeft : c ∈ insert a (insert c C) := by simp
      have hcRight : c ∉ insert a (insert d C) := by
        simp [(hab.trans hbc).ne', hcd.ne, hcC]
      exact hcRight (h ▸ hcLeft)
    have hACBDne : AC ≠ BD := by
      rw [hACform, hBDform]
      intro h
      have haLeft : a ∈ insert a (insert c C) := by simp
      have haRight : a ∉ insert b (insert d C) := by
        simp [hab.ne, (hab.trans (hbc.trans hcd)).ne, haC]
      exact haRight (h ▸ haLeft)
    have hACBCne : AC ≠ BC := by
      rw [hACform, hBCform]
      intro h
      have haLeft : a ∈ insert a (insert c C) := by simp
      have haRight : a ∉ insert b (insert c C) := by
        simp [hab.ne, (hab.trans hbc).ne, haC]
      exact haRight (h ▸ haLeft)
    have hADBDne : AD ≠ BD := by
      rw [hADform, hBDform]
      intro h
      have haLeft : a ∈ insert a (insert d C) := by simp
      have haRight : a ∉ insert b (insert d C) := by
        simp [hab.ne, (hab.trans (hbc.trans hcd)).ne, haC]
      exact haRight (h ▸ haLeft)
    have hADBCne : AD ≠ BC := by
      rw [hADform, hBCform]
      intro h
      have haLeft : a ∈ insert a (insert d C) := by simp
      have haRight : a ∉ insert b (insert c C) := by
        simp [hab.ne, (hab.trans hbc).ne, haC]
      exact haRight (h ▸ haLeft)
    have hBDBCne : BD ≠ BC := by
      rw [hBDform, hBCform]
      intro h
      have hdLeft : d ∈ insert b (insert d C) := by simp
      have hdRight : d ∉ insert b (insert c C) := by
        simp [(hbc.trans hcd).ne', hcd.ne', hdC]
      exact hdRight (h ▸ hdLeft)
    have hACAD : (exchangeGraph F).Adj acV adV := by
      have hCoreCard : (insert a C).card = k - 1 := by
        rw [Finset.card_insert_of_notMem haC, hCcard]
        omega
      apply routes_adj_of_common_core hF (by omega) hCoreCard (C := insert a C)
      · change insert a C ⊆ secondInitialSegment G k
        rw [hMform]
        intro z hz
        simp only [Finset.mem_insert] at hz ⊢
        aesop
      · change insert a C ⊆ directXP G k
        rw [hXPform]
        intro z hz
        simp only [Finset.mem_insert] at hz ⊢
        aesop
      · exact hACADne
    have hADBD : (exchangeGraph F).Adj adV bdV := by
      have hCoreCard : (insert d C).card = k - 1 := by
        rw [Finset.card_insert_of_notMem hdC, hCcard]
        omega
      apply routes_adj_of_common_core hF (by omega) hCoreCard (C := insert d C)
      · change insert d C ⊆ directXP G k
        rw [hXPform]
        intro z hz
        simp only [Finset.mem_insert] at hz ⊢
        aesop
      · change insert d C ⊆ directXJ G k
        rw [hXJform]
        intro z hz
        simp only [Finset.mem_insert] at hz ⊢
        aesop
      · exact hADBDne
    have hBDBC : (exchangeGraph F).Adj bdV bcV := by
      have hCoreCard : (insert b C).card = k - 1 := by
        rw [Finset.card_insert_of_notMem hbC, hCcard]
        omega
      apply routes_adj_of_common_core hF (by omega) hCoreCard (C := insert b C)
      · change insert b C ⊆ directXJ G k
        rw [hXJform]
        intro z hz
        simp only [Finset.mem_insert] at hz ⊢
        aesop
      · change insert b C ⊆ directXQ G k
        rw [hXQform]
        intro z hz
        simp only [Finset.mem_insert] at hz ⊢
        aesop
      · exact hBDBCne
    have hBCAC : (exchangeGraph F).Adj bcV acV := by
      have hCoreCard : (insert c C).card = k - 1 := by
        rw [Finset.card_insert_of_notMem hcC, hCcard]
        omega
      apply routes_adj_of_common_core hF (by omega) hCoreCard (C := insert c C)
      · change insert c C ⊆ directXQ G k
        rw [hXQform]
        intro z hz
        simp only [Finset.mem_insert] at hz ⊢
        aesop
      · change insert c C ⊆ secondInitialSegment G k
        rw [hMform]
        intro z hz
        simp only [Finset.mem_insert] at hz ⊢
        aesop
      · exact hACBCne.symm
    have hnACBD : ¬(exchangeGraph F).Adj acV bdV := by
      apply routes_not_adj_of_two_witnesses hF hM hXJ (x := a) (i := c)
      · exact (hab.trans hbc).ne
      · change a ∈ secondInitialSegment G k
        rw [hMform]
        simp
      · change a ∉ directXJ G k
        rw [hXJform]
        simp [hab.ne, (hab.trans (hbc.trans hcd)).ne, haC]
      · change c ∈ secondInitialSegment G k
        rw [hMform]
        simp
      · change c ∉ directXJ G k
        rw [hXJform]
        simp [hbc.ne', hcd.ne, hcC]
    have hnADBC : ¬(exchangeGraph F).Adj adV bcV := by
      apply routes_not_adj_of_two_witnesses hF hXP hXQ (x := a) (i := d)
      · exact (hab.trans (hbc.trans hcd)).ne
      · change a ∈ directXP G k
        rw [hXPform]
        simp
      · change a ∉ directXQ G k
        rw [hXQform]
        simp [hab.ne, (hab.trans hbc).ne, haC]
      · change d ∈ directXP G k
        rw [hXPform]
        simp
      · change d ∉ directXQ G k
        rw [hXQform]
        simp [(hbc.trans hcd).ne', hcd.ne', hdC]
    exact (routes_cliqueSum_no_induced_four hbad
      (show acV ≠ adV from fun h => hACADne (congrArg Subtype.val h))
      (show acV ≠ bdV from fun h => hACBDne (congrArg Subtype.val h))
      (show acV ≠ bcV from fun h => hACBCne (congrArg Subtype.val h))
      (show adV ≠ bdV from fun h => hADBDne (congrArg Subtype.val h))
      (show adV ≠ bcV from fun h => hADBCne (congrArg Subtype.val h))
      (show bdV ≠ bcV from fun h => hBDBCne (congrArg Subtype.val h))
      hACAD hADBD hBDBC hBCAC hnACBD hnADBC).elim

end Brualdi.RealizationGraph.QStar
