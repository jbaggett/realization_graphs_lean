/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
/-
# A direct proof of the crossing lemma

This file formalizes the proof printed in Sections 7.5 and 7.7.2 of the manuscript.  It works on
the arbitrary finite ordered ground `usedGround F`; in particular, it does not pass to `Fin n` and
does not use complement-and-reversal duality.
-/

import Realization.QStar

/-!
# A direct proof of the crossing lemma

The proof follows Sections 7.5 and 7.7.2 of the manuscript on the arbitrary finite ordered ground
`usedGround F`.  In particular, it does not pass to `Fin n` and does not use order-reversing
complements.
-/

namespace Brualdi.RealizationGraph.QStar

open Brualdi.Ledger
open scoped symmDiff

universe u

variable {α : Type u} [LinearOrder α] [DecidableEq α]

/-! ## The three distinguished members from Lemma 7.5 -/

/-- The paper's `X_P = [k-1] ∪ {k+2}`, on an arbitrary finite ordered ground. -/
def directXP (G : Finset α) (k : ℕ) : Finset α :=
  initialSegment G (k - 1) ∪ groundPosition G (k + 2)

/-- The paper's `X_Q = [k+1] ∖ {k-1}`, on an arbitrary finite ordered ground. -/
def directXQ (G : Finset α) (k : ℕ) : Finset α :=
  initialSegment G (k + 1) \ groundPosition G (k - 1)

/-- The paper's `X_J = [k-2] ∪ {k,k+2}`, on an arbitrary finite ordered ground. -/
def directXJ (G : Finset α) (k : ℕ) : Finset α :=
  (initialSegment G (k - 2) ∪ groundPosition G k) ∪ groundPosition G (k + 2)

/-! ## Barred members and explicit crossings -/

/-- The endpoint itself and, when it exists, its unique partner in a clique-sum. -/
private noncomputable def directBarred (L : Finset (Finset α)) (A : Finset α) :
    Finset (Finset α) := by
  classical
  exact L.filter fun X =>
    X = A ∨ ∃ (hA : A ∈ L) (hX : X ∈ L), IsCliqueSum L ⟨A, hA⟩ ⟨X, hX⟩

private theorem mem_directBarred_iff {L : Finset (Finset α)} {A X : Finset α} :
    X ∈ directBarred L A ↔
      X ∈ L ∧
        (X = A ∨ ∃ (hA : A ∈ L) (hX : X ∈ L),
          IsCliqueSum L ⟨A, hA⟩ ⟨X, hX⟩) := by
  simp [directBarred]

private theorem directCliqueSum_universal_eq_endpoint
    {V : Type*} {G : SimpleGraph V} {u v w : V}
    (hbad : G.IsCliqueSum u v) (hw : G.IsUniversalVertex w) :
    w = u ∨ w = v := by
  by_cases hwu : w = u
  · exact Or.inl hwu
  right
  rcases hbad with ⟨_huv, _hu, _hv, side,
    ⟨a, hau, hav, ha⟩, ⟨b, hbu, hbv, hb⟩, hside⟩
  by_contra hwv
  have hab : a ≠ b := by
    intro habEq
    subst b
    simp_all
  cases hsw : side w with
  | false =>
      have hwa : w ≠ a := by
        intro hwaEq
        subst a
        simp_all
      have hadj : G.Adj w a := hw a hwa.symm
      have hsides : side w = side a :=
        (hside w a hwu hwv hau hav hwa).mp hadj
      simp_all
  | true =>
      have hwb : w ≠ b := by
        intro hwbEq
        subst b
        simp_all
      have hadj : G.Adj w b := hw b hwb.symm
      have hsides : side w = side b :=
        (hside w b hwu hwv hbu hbv hwb).mp hadj
      simp_all

private theorem directCliqueSum_second_unique
    {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : G.IsCliqueSum u v) (huw : G.IsCliqueSum u w) : v = w := by
  rcases directCliqueSum_universal_eq_endpoint huv huw.2.2.1 with hwu | hwv
  · exact (huw.1 hwu.symm).elim
  · exact hwv.symm

private theorem directCliqueSum_four_le_card
    {L : Finset (Finset α)} {u v : ExchangeV L}
    (hbad : IsCliqueSum L u v) : 4 ≤ L.card := by
  rcases hbad with ⟨huv, _hu, _hv, side,
    ⟨a, hau, hav, ha⟩, ⟨b, hbu, hbv, hb⟩, _hside⟩
  have hab : a ≠ b := by
    intro habEq
    subst b
    simp_all
  have huvVal : u.val ≠ v.val := fun h => huv (Subtype.ext h)
  have huaVal : u.val ≠ a.val := fun h => hau (Subtype.ext h.symm)
  have hubVal : u.val ≠ b.val := fun h => hbu (Subtype.ext h.symm)
  have hvaVal : v.val ≠ a.val := fun h => hav (Subtype.ext h.symm)
  have hvbVal : v.val ≠ b.val := fun h => hbv (Subtype.ext h.symm)
  have habVal : a.val ≠ b.val := fun h => hab (Subtype.ext h)
  have hsub : ({u.val, v.val, a.val, b.val} : Finset (Finset α)) ⊆ L := by
    intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · exact u.prop
    · exact v.prop
    · exact a.prop
    · exact b.prop
  have hcard := Finset.card_le_card hsub
  simpa [huvVal, huaVal, hubVal, hvaVal, hvbVal, habVal] using hcard

private theorem directBarred_subset {L : Finset (Finset α)} {A : Finset α} :
    directBarred L A ⊆ L := by
  intro X hX
  exact (mem_directBarred_iff.mp hX).1

private theorem directBarred_card_le_two {L : Finset (Finset α)} {A : Finset α}
    (hA : A ∈ L) : (directBarred L A).card ≤ 2 := by
  by_cases hpartner : ∃ (Y : Finset α) (hY : Y ∈ L),
      IsCliqueSum L ⟨A, hA⟩ ⟨Y, hY⟩
  · obtain ⟨Y, hY, hbadY⟩ := hpartner
    have hsub : directBarred L A ⊆ {A, Y} := by
      intro X hX
      rcases (mem_directBarred_iff.mp hX).2 with rfl | ⟨hA', hX', hbadX⟩
      · simp
      · have hEq : (⟨X, hX'⟩ : ExchangeV L) = ⟨Y, hY⟩ :=
          directCliqueSum_second_unique hbadX hbadY
        have : X = Y := congrArg Subtype.val hEq
        simp [this]
    have hpair : ({A, Y} : Finset (Finset α)).card ≤ 2 := by
      by_cases hAY : A = Y <;> simp [hAY]
    exact (Finset.card_le_card hsub).trans hpair
  · have hsub : directBarred L A ⊆ {A} := by
      intro X hX
      rcases (mem_directBarred_iff.mp hX).2 with rfl | ⟨hA', hX', hbadX⟩
      · simp
      · exact (hpartner ⟨X, hX', hbadX⟩).elim
    exact (Finset.card_le_card hsub).trans (by simp)

private theorem directBarred_two_forces_four {L : Finset (Finset α)} {A : Finset α}
    (hA : A ∈ L) (hcard : (directBarred L A).card = 2) : 4 ≤ L.card := by
  by_contra hlt
  have hnpartner : ¬ ∃ (Y : Finset α) (hY : Y ∈ L),
      IsCliqueSum L ⟨A, hA⟩ ⟨Y, hY⟩ := by
    rintro ⟨Y, hY, hbad⟩
    exact hlt (directCliqueSum_four_le_card hbad)
  have hEq : directBarred L A = {A} := by
    apply Finset.Subset.antisymm
    · intro X hX
      rcases (mem_directBarred_iff.mp hX).2 with rfl | ⟨hA', hX', hbadX⟩
      · simp
      · exact (hnpartner ⟨X, hX', hbadX⟩).elim
    · intro X hX
      have hXA : X = A := by simpa using hX
      subst X
      exact mem_directBarred_iff.mpr ⟨hA, Or.inl rfl⟩
  rw [hEq] at hcard
  simp at hcard

private theorem exists_mem_not_directBarred {L : Finset (Finset α)} {A : Finset α}
    (hA : A ∈ L) (hL : 2 ≤ L.card) : ∃ X ∈ L, X ∉ directBarred L A := by
  by_contra hnone
  have hsub : L ⊆ directBarred L A := by
    intro X hX
    by_contra hXout
    exact hnone ⟨X, hX, hXout⟩
  have hEq : L = directBarred L A := Finset.Subset.antisymm hsub directBarred_subset
  have hbarLe : (directBarred L A).card ≤ 2 := directBarred_card_le_two hA
  have hbarTwo : (directBarred L A).card = 2 := by
    have hbarGe : 2 ≤ (directBarred L A).card := by
      rw [← hEq]
      exact hL
    omega
  have hfour : 4 ≤ L.card := directBarred_two_forces_four hA hbarTwo
  rw [hEq] at hfour
  omega

/-- Every nonempty layer has a member allowed by the crossing statement. -/
private theorem exists_directAllowed {L : Finset (Finset α)} {A : Finset α}
    (hA : A ∈ L) :
    ∃ X ∈ L, L.card = 1 ∨ X ∉ directBarred L A := by
  by_cases hcard : L.card = 1
  · exact ⟨A, hA, Or.inl hcard⟩
  · have hpos : 0 < L.card := Finset.card_pos.mpr ⟨A, hA⟩
    have htwo : 2 ≤ L.card := by omega
    obtain ⟨X, hXL, hXout⟩ := exists_mem_not_directBarred hA htwo
    exact ⟨X, hXL, Or.inr hXout⟩

private theorem directAllowed_iff_statement
    {L : Finset (Finset α)} {A X : Finset α} (hX : X ∈ L) :
    (L.card = 1 ∨ X ∉ directBarred L A) ↔
      (L.card = 1 ∨
        (X ≠ A ∧ ∀ (hA : A ∈ L) (hX' : X ∈ L),
          ¬ IsCliqueSum L ⟨A, hA⟩ ⟨X, hX'⟩)) := by
  constructor
  · rintro (hcard | hout)
    · exact Or.inl hcard
    · right
      refine ⟨?_, ?_⟩
      · intro hXA
        apply hout
        exact mem_directBarred_iff.mpr ⟨hX, Or.inl hXA⟩
      · intro hA hX' hbad
        apply hout
        exact mem_directBarred_iff.mpr ⟨hX, Or.inr ⟨hA, hX', hbad⟩⟩
  · rintro (hcard | ⟨hXA, hncs⟩)
    · exact Or.inl hcard
    · right
      intro hbar
      rcases (mem_directBarred_iff.mp hbar).2 with h | ⟨hA, hX', hbad⟩
      · exact hXA h
      · exact hncs hA hX' hbad

private theorem mem_usedGround_direct {F : Finset (Finset α)} {X : Finset α}
    (hX : X ∈ F) : X ⊆ usedGround F := by
  intro x hx
  rw [usedGround, Finset.mem_biUnion]
  exact ⟨X, hX, hx⟩

/-- An edge between the two layers has the explicit replacement form used in the conclusion. -/
private theorem replacement_of_adj_between_layers
    {F : Finset (Finset α)} {k : ℕ} (hF : IsShifted F k) {e : α}
    {Y X : Finset α} (hY : Y ∈ layerAbove F e) (hX : X ∈ layerBelow F e)
    (hAdj : (exchangeGraph F).Adj
      ⟨Y, (Finset.mem_filter.mp hY).1⟩ ⟨X, (Finset.mem_filter.mp hX).1⟩) :
    ∃ ξ : α, ξ ≠ e ∧ ξ ∉ Y ∧ X = insert ξ (Y.erase e) := by
  have hYF : Y ∈ F := (Finset.mem_filter.mp hY).1
  have hXF : X ∈ F := (Finset.mem_filter.mp hX).1
  have heY : e ∈ Y := (Finset.mem_filter.mp hY).2
  have heX : e ∉ X := (Finset.mem_filter.mp hX).2
  have hcard : Y.card = X.card :=
    (hF.2.1 Y hYF).trans (hF.2.1 X hXF).symm
  have hYXone : (Y \ X).card = 1 := by
    apply (card_symmDiff_eq_two_iff hcard).mp
    simp only [exchangeGraph, SimpleGraph.fromRel_adj] at hAdj
    rcases hAdj.2 with h | h
    · exact h
    · simpa [symmDiff_comm] using h
  have hYX : Y \ X = {e} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨Finset.mem_sdiff.mpr ⟨heY, heX⟩, ?_⟩
    intro z hz
    have hsub : ({e, z} : Finset α) ⊆ Y \ X := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Finset.mem_sdiff.mpr ⟨heY, heX⟩
      · have hwz : w = z := by simpa using hw
        exact hwz ▸ hz
    by_contra hze
    have htwo : 2 ≤ (Y \ X).card := by
      have := Finset.card_le_card hsub
      simpa [hze, Ne.symm hze] using this
    omega
  have hXYone : (X \ Y).card = 1 := by
    rw [Finset.card_sdiff_comm hcard.symm]
    exact hYXone
  obtain ⟨ξ, hξ⟩ := Finset.card_eq_one.mp hXYone
  have hξX : ξ ∈ X := (Finset.mem_sdiff.mp (by simp [hξ] : ξ ∈ X \ Y)).1
  have hξY : ξ ∉ Y := (Finset.mem_sdiff.mp (by simp [hξ] : ξ ∈ X \ Y)).2
  have hξe : ξ ≠ e := by
    intro h
    exact heX (h ▸ hξX)
  exact ⟨ξ, hξe, hξY,
    eq_insert_erase_of_sdiff_eq_singletons hξ hYX⟩

private theorem complete_of_small_ground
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
    · have hVGround : V.val ⊆ usedGround F := mem_usedGround_direct V.prop
      have hUGround : U.val ⊆ usedGround F := mem_usedGround_direct U.prop
      have hsub : U.val \ V.val ⊆ usedGround F \ V.val := by
        intro x hx
        exact Finset.mem_sdiff.mpr
          ⟨hUGround (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
      have hdisj : Disjoint V.val (usedGround F \ V.val) := by
        exact Finset.disjoint_sdiff
      have hunion : V.val ∪ (usedGround F \ V.val) = usedGround F := by
        exact Finset.union_sdiff_of_subset hVGround
      have hcount := Finset.card_union_of_disjoint hdisj
      rw [hunion, hF.2.1 V.val V.prop] at hcount
      have := Finset.card_le_card hsub
      omega
  have hone : (U.val \ V.val).card = 1 := by omega
  simp only [exchangeGraph, SimpleGraph.fromRel_adj]
  refine ⟨hUV, Or.inl ((card_symmDiff_eq_two_iff hcard).mpr hone)⟩

private theorem direct_coordinate_data (G : Finset α) {k : ℕ}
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

private theorem galeLE_insert_same {C D : Finset α} {x : α}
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

/-- The usual least-set argument with one unavailable point. -/
private theorem galeLE_of_card_eq_of_lowerClosed_away {A B : Finset α} {i : α}
    (hcard : A.card = B.card) (hiB : i ∉ B)
    (hclosed : ∀ j ∈ A, ∀ y, y < j → y ≠ i → y ∈ A) :
    GaleLE A B := by
  intro x
  by_cases hAhi : (A.filter fun a => x ≤ a).Nonempty
  · obtain ⟨j, hj⟩ := hAhi
    have hjA : j ∈ A := (Finset.mem_filter.mp hj).1
    have hxj : x ≤ j := (Finset.mem_filter.mp hj).2
    have hlowSubset : (B.filter fun b => b < x) ⊆ (A.filter fun a => a < x) := by
      intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      exact ⟨hclosed j hjA y (hy.2.trans_le hxj) (fun hyi => hiB (hyi ▸ hy.1)), hy.2⟩
    have hlowcard := Finset.card_le_card hlowSubset
    have hpartA :
        (A.filter fun a => x ≤ a).card + (A.filter fun a => a < x).card = A.card := by
      simpa [not_le] using
        (Finset.card_filter_add_card_filter_not (s := A) (p := fun a => x ≤ a))
    have hpartB :
        (B.filter fun b => x ≤ b).card + (B.filter fun b => b < x).card = B.card := by
      simpa [not_le] using
        (Finset.card_filter_add_card_filter_not (s := B) (p := fun b => x ≤ b))
    omega
  · have hz : (A.filter fun a => x ≤ a).card = 0 :=
      Finset.not_nonempty_iff_eq_empty.mp hAhi ▸ rfl
    omega

private theorem initialSegment_ambient_lowerClosed
    {F : Finset (Finset α)} {k j : ℕ} (hF : IsShifted F k) :
    ∀ x ∈ initialSegment (usedGround F) j, ∀ y, y < x →
      y ∈ initialSegment (usedGround F) j := by
  intro x hx y hyx
  exact initialSegment_downwardClosed
    (fun e he z hze => usedGround_downwardClosed hF he hze) hx hyx

private theorem direct_point_le_of_notMem_initial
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

private theorem direct_le_last_of_mem_initial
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

private theorem direct_mem_XP_of_far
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
    direct_coordinate_data G hk hgroundG
  have hxG : x ∈ G := mem_usedGround_direct hXF hxX
  have hxC : x ∉ C := fun h => hxU (initialSegment_mono G (by omega) h)
  have hCcard : C.card = k - 1 := card_initialSegment_of_le (by omega)
  have hXcard : X.card = k := hF.2.1 X hXF
  have hEraseCard : (X.erase x).card = k - 1 := by
    rw [Finset.card_erase_of_mem hxX, hXcard]
  have hCX : GaleLE C (X.erase x) := by
    apply galeLE_of_card_eq_of_lowerClosed
    · exact hCcard.trans hEraseCard.symm
    · exact initialSegment_ambient_lowerClosed hF
  have hInsertX : insert x C ∈ F := by
    have hGale : GaleLE (insert x C) X := by
      rw [← Finset.insert_erase hxX]
      exact galeLE_insert_same hxC (Finset.notMem_erase x X) hCX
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
    exact direct_point_le_of_notMem_initial G (by omega) d hdEnum hxG hxU
  have hdSet : insert d C ∈ F := by
    by_cases hdx : d = x
    · simpa [hdx] using hInsertX
    · exact outerArm_down_closed hF hInsertX hxC hdC (lt_of_le_of_ne hdLe hdx)
  simpa [directXP, G, C, hd, Finset.union_comm] using hdSet

private theorem direct_mem_XQ_of_missing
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
    direct_coordinate_data G hk hgroundG
  have hiU : i ∈ U := initialSegment_mono G (by omega) hiC
  have hUcard : U.card = k + 1 := card_initialSegment_of_le (by omega)
  have hAcard : (U.erase i).card = k := by
    rw [Finset.card_erase_of_mem hiU, hUcard]
    omega
  have hXcard : X.card = k := hF.2.1 X hXF
  have hclosed : ∀ j ∈ U.erase i, ∀ y, y < j → y ≠ i → y ∈ U.erase i := by
    intro j hj y hyj hyi
    exact Finset.mem_erase.mpr ⟨hyi,
      initialSegment_ambient_lowerClosed hF j (Finset.mem_of_mem_erase hj) y hyj⟩
  have hUX : GaleLE (U.erase i) X :=
    galeLE_of_card_eq_of_lowerClosed_away (hAcard.trans hXcard.symm) hiX hclosed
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
    exact direct_le_last_of_mem_initial G (by omega)
      (show k - 1 ≤ G.card by omega) a haEnum hiC
  have hUaF : U.erase a ∈ F := by
    by_cases hiaEq : i = a
    · simpa [hiaEq] using hUiF
    · exact innerArm_up_closed hF hUiF hiU haU (lt_of_le_of_ne hia hiaEq)
  simpa [directXQ, G, U, ha, Finset.sdiff_singleton_eq_erase] using hUaF

private theorem direct_mem_XJ_of_far_and_missing
    {F : Finset (Finset α)} {k : ℕ} (hF : IsShifted F k)
    (hk : 2 ≤ k) (hground : k + 2 ≤ (usedGround F).card)
    {X : Finset α} (hXF : X ∈ F) {x i : α} (hxX : x ∈ X)
    (hxU : x ∉ initialSegment (usedGround F) (k + 1))
    (hiC : i ∈ initialSegment (usedGround F) (k - 1)) (hiX : i ∉ X) :
    directXJ (usedGround F) k ∈ F := by
  let G := usedGround F
  let C := initialSegment G (k - 1)
  let I := initialSegment G k
  let U := initialSegment G (k + 1)
  have hgroundG : k + 2 ≤ G.card := by simpa [G] using hground
  change x ∉ U at hxU
  change i ∈ C at hiC
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hbc, hcd⟩ :=
    direct_coordinate_data G hk hgroundG
  have hxG : x ∈ G := mem_usedGround_direct hXF hxX
  have hiI : i ∈ I := initialSegment_mono G (by omega) hiC
  have hxI : x ∉ I := fun h => hxU (initialSegment_mono G (by omega) h)
  have hIcard : I.card = k := card_initialSegment_of_le (by omega)
  have hJcard : (I.erase i).card = k - 1 := by
    rw [Finset.card_erase_of_mem hiI, hIcard]
  have hXcard : X.card = k := hF.2.1 X hXF
  have hEraseCard : (X.erase x).card = k - 1 := by
    rw [Finset.card_erase_of_mem hxX, hXcard]
  have hiErase : i ∉ X.erase x := fun h => hiX (Finset.mem_of_mem_erase h)
  have hclosed : ∀ j ∈ I.erase i, ∀ y, y < j → y ≠ i → y ∈ I.erase i := by
    intro j hj y hyj hyi
    exact Finset.mem_erase.mpr ⟨hyi,
      initialSegment_ambient_lowerClosed hF j (Finset.mem_of_mem_erase hj) y hyj⟩
  have hLower : GaleLE (I.erase i) (X.erase x) :=
    galeLE_of_card_eq_of_lowerClosed_away (hJcard.trans hEraseCard.symm) hiErase hclosed
  have hInsertX : insert x (I.erase i) ∈ F := by
    have hGale : GaleLE (insert x (I.erase i)) X := by
      rw [← Finset.insert_erase hxX]
      exact galeLE_insert_same
        (fun h => hxI (Finset.mem_of_mem_erase h)) (Finset.notMem_erase x X) hLower
    exact ((isShifted_iff_isGaleIdeal F k).mp hF).2.2 X hXF _ (by
      rw [Finset.card_insert_of_notMem (fun h => hxI (Finset.mem_of_mem_erase h)), hJcard]
      omega) hGale
  have hdU : d ∉ U := by
    have : d ∈ groundPosition G (k + 2) := by simp [hd]
    exact (Finset.mem_sdiff.mp this).2
  have hdI : d ∉ I := fun h => hdU (initialSegment_mono G (by omega) h)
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
    exact direct_point_le_of_notMem_initial G (by omega) d hdEnum hxG hxU
  have hInsertD : insert d (I.erase i) ∈ F := by
    by_cases hdx : d = x
    · simpa [hdx] using hInsertX
    · exact outerArm_down_closed hF hInsertX
        (fun h => hxI (Finset.mem_of_mem_erase h))
        (fun h => hdI (Finset.mem_of_mem_erase h)) (lt_of_le_of_ne hdLe hdx)
  have haC : a ∈ C := by
    have : a ∈ groundPosition G (k - 1) := by simp [ha]
    exact (Finset.mem_sdiff.mp this).1
  have haI : a ∈ I := initialSegment_mono G (by omega) haC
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
    exact direct_le_last_of_mem_initial G (by omega)
      (show k - 1 ≤ G.card by omega) a haEnum hiC
  have hDesired : insert d (I.erase a) ∈ F := by
    by_cases hiaEq : i = a
    · simpa [hiaEq] using hInsertD
    · have hiaLt : i < a := lt_of_le_of_ne hia hiaEq
      have hid : i ≠ d := fun h => hdI (h ▸ hiI)
      have had : a ≠ d := fun h => hdI (h ▸ haI)
      have haW : a ∈ insert d (I.erase i) := by
        exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_erase.mpr ⟨Ne.symm hiaEq, haI⟩))
      have hiW : i ∉ insert d (I.erase i) := by
        simp [hid]
      have hshift := hF.2.2 (insert d (I.erase i)) hInsertD i a haW hiaLt hiW
      have hErase : (insert d (I.erase i)).erase a =
          insert d ((I.erase i).erase a) := by
        ext z
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hza, hzd | hz⟩
          · exact Or.inl hzd
          · exact Or.inr ⟨hza, hz⟩
        · rintro (hzd | ⟨hza, hz⟩)
          · subst z
            exact ⟨had.symm, Or.inl rfl⟩
          · exact ⟨hza, Or.inr hz⟩
      have hInner : insert i ((I.erase i).erase a) = I.erase a := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hza, _hzi, hzI⟩)
          · exact ⟨hiaEq, hiI⟩
          · exact ⟨hza, hzI⟩
        · rintro ⟨hza, hzI⟩
          by_cases hzi : z = i
          · exact Or.inl hzi
          · exact Or.inr ⟨hza, hzi, hzI⟩
      have heq : insert i ((insert d (I.erase i)).erase a) = insert d (I.erase a) := by
        rw [hErase, Finset.insert_comm i d, hInner]
      rw [heq] at hshift
      exact hshift
  have hcore : initialSegment G (k - 2) ∪ groundPosition G k = I.erase a := by
    calc
      initialSegment G (k - 2) ∪ groundPosition G k =
          secondInitialSegment G (k - 1) := by
            rw [secondInitialSegment, groundPosition]
            have hsub : k - 1 - 1 = k - 2 := by omega
            have hadd : k - 1 + 1 = k := by omega
            rw [hsub, hadd]
      _ = initialSegment G k \ groundPosition G (k - 1) :=
        secondInitialSegment_pred_eq_initial_sdiff_position_pred G hk
      _ = I.erase a := by
        rw [ha, Finset.sdiff_singleton_eq_erase]
  have hrepr : directXJ G k = insert d (I.erase a) := by
    rw [directXJ, hcore, hd]
    ext z
    simp [or_comm]
  change directXJ G k ∈ F
  rw [hrepr]
  exact hDesired

private theorem direct_adj_of_common_core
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

private theorem direct_adj_of_common_upper
    {F : Finset (Finset α)} {k : ℕ} (hF : IsShifted F k)
    {U X Y : Finset α} (hUcard : U.card = k + 1)
    (hXU : X ⊆ U) (hYU : Y ⊆ U) (hXF : X ∈ F) (hYF : Y ∈ F)
    (hXY : X ≠ Y) :
    (exchangeGraph F).Adj ⟨X, hXF⟩ ⟨Y, hYF⟩ := by
  have hcard : X.card = Y.card :=
    (hF.2.1 X hXF).trans (hF.2.1 Y hYF).symm
  have hnonempty : (X \ Y).Nonempty := Finset.sdiff_nonempty.mpr (by
    intro hsub
    exact hXY (Finset.eq_of_subset_of_card_le hsub hcard.ge))
  have hsub : X \ Y ⊆ U \ Y := by
    intro z hz
    exact Finset.mem_sdiff.mpr
      ⟨hXU (Finset.mem_sdiff.mp hz).1, (Finset.mem_sdiff.mp hz).2⟩
  have hUYcard : (U \ Y).card = 1 := by
    rw [Finset.card_sdiff_of_subset hYU, hUcard, hF.2.1 Y hYF]
    omega
  have hone : (X \ Y).card = 1 := by
    have hpos := Finset.one_le_card.mpr hnonempty
    have hle := Finset.card_le_card hsub
    omega
  simp only [exchangeGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun h => hXY (congrArg Subtype.val h),
    Or.inl ((card_symmDiff_eq_two_iff hcard).mpr hone)⟩

private theorem direct_not_adj_of_far_and_missing
    {F : Finset (Finset α)} {k : ℕ} (hF : IsShifted F k)
    {C U X Y : Finset α} {x i : α}
    (hCU : C ⊆ U) (hXF : X ∈ F) (hYF : Y ∈ F)
    (hxX : x ∈ X) (hxU : x ∉ U) (hYU : Y ⊆ U)
    (hiC : i ∈ C) (hiX : i ∈ X) (hiY : i ∉ Y) :
    ¬(exchangeGraph F).Adj ⟨X, hXF⟩ ⟨Y, hYF⟩ := by
  have hxi : x ≠ i := fun h => hxU (h ▸ hCU hiC)
  have hpair : ({x, i} : Finset α) ⊆ X \ Y := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_sdiff.mpr ⟨hxX, fun hxY => hxU (hYU hxY)⟩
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

private theorem direct_eq_bottom_of_between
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

private theorem mem_yFamily_has_arm_shape
    {G : Finset α} {k : ℕ} {r s : α} {X : Finset α}
    (hX : X ∈ yFamily G k r s) :
    initialSegment G (k - 1) ⊆ X ∨ X ⊆ initialSegment G (k + 1) := by
  rw [yFamily] at hX
  rcases Finset.mem_union.mp hX with hcenterOrP | hQ
  · rcases Finset.mem_union.mp hcenterOrP with hcenter | hP
    · rcases Finset.mem_insert.mp hcenter with hI | hM
      · left
        rw [hI]
        exact initialSegment_mono G (by omega)
      · have hM' : X = secondInitialSegment G k := by simpa using hM
        left
        rw [hM']
        intro z hz
        have : z ∈ initialSegment G k ∩ secondInitialSegment G k := by
          rw [initialSegment_inter_secondInitialSegment]
          exact hz
        exact (Finset.mem_inter.mp this).2
    · left
      rw [yOuterArm] at hP
      obtain ⟨a, _ha, rfl⟩ := Finset.mem_image.mp hP
      exact Finset.subset_insert _ _
  · right
    rw [yInnerArm] at hQ
    obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hQ
    exact Finset.erase_subset _ _

/-- **Lemma 7.5 (three kinds), coordinate form.**  The three alternatives are mutually exclusive
from their displayed membership conditions.  In the middle alternative the family is exactly a
`yFamily`; in the last alternative it is neither a `yFamily` nor complete. -/
theorem threeKinds_direct {F : Finset (Finset α)} {k : ℕ} (hF : IsShifted F k)
    (hk : 2 ≤ k) (hground : k + 2 ≤ (usedGround F).card) :
    (((directXP (usedGround F) k ∉ F ∨ directXQ (usedGround F) k ∉ F) ∧
        ∀ U V : ExchangeV F, U ≠ V → (exchangeGraph F).Adj U V) ∨
      (directXP (usedGround F) k ∈ F ∧ directXQ (usedGround F) k ∈ F ∧
        directXJ (usedGround F) k ∉ F ∧
        ∃ r s : α,
          r ∈ usedGround F ∧ r ∉ initialSegment (usedGround F) (k + 1) ∧
          s ∈ initialSegment (usedGround F) (k - 1) ∧
          F = yFamily (usedGround F) k r s) ∨
      (directXP (usedGround F) k ∈ F ∧ directXQ (usedGround F) k ∈ F ∧
        directXJ (usedGround F) k ∈ F ∧
        (∀ r s : α,
          r ∈ usedGround F → r ∉ initialSegment (usedGround F) (k + 1) →
          s ∈ initialSegment (usedGround F) (k - 1) →
          F ≠ yFamily (usedGround F) k r s) ∧
        ∃ U V : ExchangeV F, U ≠ V ∧ ¬(exchangeGraph F).Adj U V)) := by
  classical
  let G := usedGround F
  let C := initialSegment G (k - 1)
  let I := initialSegment G k
  let M := secondInitialSegment G k
  let U := initialSegment G (k + 1)
  have hgroundG : k + 2 ≤ G.card := by simpa [G] using hground
  have hCcard : C.card = k - 1 := card_initialSegment_of_le (by omega)
  have hIcard : I.card = k := card_initialSegment_of_le (by omega)
  have hUcard : U.card = k + 1 := card_initialSegment_of_le (by omega)
  have hInter : I ∩ M = C := by
    exact initialSegment_inter_secondInitialSegment G k
  have hUnion : I ∪ M = U := by
    exact initialSegment_union_secondInitialSegment G k
  have hMcard : M.card = k := by
    have h := Finset.card_union_add_card_inter I M
    rw [hUnion, hInter, hUcard, hCcard, hIcard] at h
    omega
  have hCI : C ⊆ I := initialSegment_mono G (by omega)
  have hIU : I ⊆ U := initialSegment_mono G (by omega)
  have hCU : C ⊆ U := hCI.trans hIU
  have hCM : C ⊆ M := by
    intro z hz
    have : z ∈ I ∩ M := hInter.symm ▸ hz
    exact (Finset.mem_inter.mp this).2
  have hMU : M ⊆ U := by
    intro z hz
    exact hUnion ▸ Finset.mem_union_right I hz
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hbc, hcd⟩ :=
    direct_coordinate_data G hk hgroundG
  have haC : a ∈ C := by
    have : a ∈ groundPosition G (k - 1) := by simp [ha]
    exact (Finset.mem_sdiff.mp this).1
  have hdU : d ∉ U := by
    have : d ∈ groundPosition G (k + 2) := by simp [hd]
    exact (Finset.mem_sdiff.mp this).2
  have hCXP : C ⊆ directXP G k := by
    intro z hz
    exact Finset.mem_union_left _ hz
  have hdXP : d ∈ directXP G k := by
    rw [directXP, hd]
    simp
  have hXQU : directXQ G k ⊆ U := by
    intro z hz
    exact (Finset.mem_sdiff.mp hz).1
  have haXQ : a ∉ directXQ G k := by
    rw [directXQ, ha, Finset.sdiff_singleton_eq_erase]
    exact Finset.notMem_erase _ _
  have hXJcore : initialSegment G (k - 2) ∪ groundPosition G k = I.erase a := by
    calc
      initialSegment G (k - 2) ∪ groundPosition G k =
          secondInitialSegment G (k - 1) := by
            rw [secondInitialSegment, groundPosition]
            have hsub : k - 1 - 1 = k - 2 := by omega
            have hadd : k - 1 + 1 = k := by omega
            rw [hsub, hadd]
      _ = initialSegment G k \ groundPosition G (k - 1) :=
        secondInitialSegment_pred_eq_initial_sdiff_position_pred G hk
      _ = I.erase a := by rw [ha, Finset.sdiff_singleton_eq_erase]
  have hXJrepr : directXJ G k = insert d (I.erase a) := by
    rw [directXJ, hXJcore, hd]
    ext z
    simp [or_comm]
  have hdXJ : d ∈ directXJ G k := by rw [hXJrepr]; simp
  have haXJ : a ∉ directXJ G k := by
    rw [hXJrepr]
    simp [haC, hCI haC, (hab.trans (hbc.trans hcd)).ne]
  by_cases hXP : directXP G k ∈ F
  · by_cases hXQ : directXQ G k ∈ F
    · by_cases hXJ : directXJ G k ∈ F
      · right
        right
        have hNoY : ∀ r s : α,
            r ∈ G → r ∉ initialSegment G (k + 1) →
            s ∈ initialSegment G (k - 1) → F ≠ yFamily G k r s := by
          intro r s hrG hrU hsC hEq
          have hmem : directXJ G k ∈ yFamily G k r s := hEq ▸ hXJ
          rcases mem_yFamily_has_arm_shape hmem with hcore | hupper
          · exact haXJ (hcore haC)
          · exact hdU (hupper hdXJ)
        have hne : directXP G k ≠ directXQ G k := by
          intro h
          exact hdU (hXQU (h ▸ hdXP))
        have hnotAdj : ¬(exchangeGraph F).Adj
            ⟨directXP G k, hXP⟩ ⟨directXQ G k, hXQ⟩ :=
          direct_not_adj_of_far_and_missing hF hCU hXP hXQ hdXP hdU hXQU
            haC (hCXP haC) haXQ
        exact ⟨hXP, hXQ, hXJ, hNoY,
          ⟨⟨directXP G k, hXP⟩, ⟨directXQ G k, hXQ⟩,
            fun h => hne (congrArg Subtype.val h), hnotAdj⟩⟩
      · right
        left
        have hshape : ∀ X ∈ F, C ⊆ X ∨ X ⊆ U := by
          intro X hXF
          by_cases hCX : C ⊆ X
          · exact Or.inl hCX
          by_cases hXU : X ⊆ U
          · exact Or.inr hXU
          obtain ⟨i, hiC, hiX⟩ := Finset.not_subset.mp hCX
          obtain ⟨x, hxX, hxU⟩ := Finset.not_subset.mp hXU
          exact (hXJ (direct_mem_XJ_of_far_and_missing hF hk hground
            hXF hxX hxU hiC hiX)).elim
        have hnePXQ : directXP G k ≠ directXQ G k := by
          intro h
          exact hdU (hXQU (h ▸ hdXP))
        have hpairSub : ({directXP G k, directXQ G k} : Finset (Finset α)) ⊆ F := by
          intro X hX
          rcases Finset.mem_insert.mp hX with rfl | hX
          · exact hXP
          · have : X = directXQ G k := by simpa using hX
            exact this ▸ hXQ
        have htwo : 2 ≤ F.card := by
          have := Finset.card_le_card hpairSub
          simpa [hnePXQ] using this
        obtain ⟨m₁, m₂, hm₁, hm₂, _hcard2, _hcard3⟩ := lemma1_bottom hF htwo
        have hm₁eq : m₁ = I := galeLeast_eq_initialSegment hF hm₁
        have hm₂eq : m₂ = M := galeSecondLeast_eq_secondInitialSegment hF htwo hm₁ hm₂
        have hIF : I ∈ F := hm₁eq ▸ hm₁.1
        have hMF : M ∈ F := hm₂eq ▸ hm₂.1
        have hXPrepr : directXP G k = insert d C := by
          rw [directXP, hd]
          ext z
          simp [C, or_comm]
        have hXQrepr : directXQ G k = U.erase a := by
          rw [directXQ, ha, Finset.sdiff_singleton_eq_erase]
        let Pidx := G.filter fun x => x ∉ U ∧ insert x C ∈ F
        let Qidx := C.filter fun i => U.erase i ∈ F
        have hdG : d ∈ G := mem_usedGround_direct hXP hdXP
        have hPne : Pidx.Nonempty := by
          refine ⟨d, Finset.mem_filter.mpr ⟨hdG, hdU, ?_⟩⟩
          rwa [← hXPrepr]
        have hQne : Qidx.Nonempty := by
          refine ⟨a, Finset.mem_filter.mpr ⟨haC, ?_⟩⟩
          rwa [← hXQrepr]
        let r := Pidx.max' hPne
        let s := Qidx.min' hQne
        have hrP : r ∈ Pidx := Finset.max'_mem _ _
        have hsQ : s ∈ Qidx := Finset.min'_mem _ _
        have hrData : r ∈ G ∧ r ∉ U ∧ insert r C ∈ F :=
          Finset.mem_filter.mp hrP
        have hsData : s ∈ C ∧ U.erase s ∈ F := Finset.mem_filter.mp hsQ
        refine ⟨hXP, hXQ, hXJ, r, s, hrData.1, hrData.2.1, hsData.1, ?_⟩
        change F = yFamily G k r s
        apply Finset.Subset.antisymm
        · intro X hXF
          by_cases hCX : C ⊆ X
          · by_cases hXU : X ⊆ U
            · rcases direct_eq_bottom_of_between (hF.2.1 X hXF)
                  hIcard hMcard hUcard hInter hUnion hCX hXU with hXI | hXM
              · rw [hXI, yFamily]
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [I]))
              · rw [hXM, yFamily]
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [M]))
            · obtain ⟨x, hxX, hxU⟩ := Finset.not_subset.mp hXU
              have hxG : x ∈ G := mem_usedGround_direct hXF hxX
              have hxC : x ∉ C := fun hx => hxU (hCU hx)
              have hsub : insert x C ⊆ X := Finset.insert_subset hxX hCX
              have hrepr : X = insert x C := by
                symm
                apply Finset.eq_of_subset_of_card_le hsub
                rw [Finset.card_insert_of_notMem hxC, hCcard, hF.2.1 X hXF]
                omega
              have hxP : x ∈ Pidx :=
                Finset.mem_filter.mpr ⟨hxG, hxU, hrepr ▸ hXF⟩
              have hxr : x ≤ r := Finset.le_max' Pidx x hxP
              rw [hrepr, yFamily]
              apply Finset.mem_union_left
              apply Finset.mem_union_right
              rw [yOuterArm]
              exact Finset.mem_image.mpr
                ⟨x, Finset.mem_filter.mpr ⟨hxG, hxU, hxr⟩, rfl⟩
          · have hXU : X ⊆ U := (hshape X hXF).resolve_left hCX
            obtain ⟨i, hiC, hiX⟩ := Finset.not_subset.mp hCX
            have hiU : i ∈ U := hCU hiC
            have hrepr : X = U.erase i := by
              apply Finset.eq_of_subset_of_card_le
              · intro z hz
                exact Finset.mem_erase.mpr ⟨fun hzi => hiX (hzi ▸ hz), hXU hz⟩
              · rw [Finset.card_erase_of_mem hiU, hUcard, hF.2.1 X hXF]
                omega
            have hiQ : i ∈ Qidx := Finset.mem_filter.mpr ⟨hiC, hrepr ▸ hXF⟩
            have hsi : s ≤ i := Finset.min'_le Qidx i hiQ
            rw [hrepr, yFamily]
            apply Finset.mem_union_right
            rw [yInnerArm]
            exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hiC, hsi⟩, rfl⟩
        · intro X hX
          rw [yFamily] at hX
          rcases Finset.mem_union.mp hX with hcenterOrP | hQ
          · rcases Finset.mem_union.mp hcenterOrP with hcenter | hP
            · rcases Finset.mem_insert.mp hcenter with hXI | hXM
              · exact hXI ▸ hIF
              · have : X = M := by simpa using hXM
                exact this ▸ hMF
            · rw [yOuterArm] at hP
              obtain ⟨x, hxSource, rfl⟩ := Finset.mem_image.mp hP
              obtain ⟨hxG, hxU, hxr⟩ := Finset.mem_filter.mp hxSource
              by_cases hxrEq : x = r
              · simpa [hxrEq] using hrData.2.2
              · exact outerArm_down_closed hF hrData.2.2
                  (fun hrC => hrData.2.1 (hCU hrC))
                  (fun hxC => hxU (hCU hxC)) (lt_of_le_of_ne hxr hxrEq)
          · rw [yInnerArm] at hQ
            obtain ⟨i, hiSource, rfl⟩ := Finset.mem_image.mp hQ
            obtain ⟨hiC, hsi⟩ := Finset.mem_filter.mp hiSource
            by_cases hsiEq : s = i
            · simpa [hsiEq] using hsData.2
            · exact innerArm_up_closed hF hsData.2 (hCU hsData.1) (hCU hiC)
                (lt_of_le_of_ne hsi hsiEq)
    · left
      refine ⟨Or.inr hXQ, ?_⟩
      intro P Q hPQ
      have hPC : C ⊆ P.val := by
        intro i hiC
        by_contra hiP
        exact hXQ (direct_mem_XQ_of_missing hF hk hground P.prop hiC hiP)
      have hQC : C ⊆ Q.val := by
        intro i hiC
        by_contra hiQ
        exact hXQ (direct_mem_XQ_of_missing hF hk hground Q.prop hiC hiQ)
      exact direct_adj_of_common_core hF (by omega) hCcard hPC hQC
        P.prop Q.prop (fun h => hPQ (Subtype.ext h))
  · left
    refine ⟨Or.inl hXP, ?_⟩
    intro P Q hPQ
    have hPU : P.val ⊆ U := by
      intro x hxP
      by_contra hxU
      exact hXP (direct_mem_XP_of_far hF hk hground P.prop hxP hxU)
    have hQU : Q.val ⊆ U := by
      intro x hxQ
      by_contra hxU
      exact hXP (direct_mem_XP_of_far hF hk hground Q.prop hxQ hxU)
    exact direct_adj_of_common_upper hF hUcard hPU hQU P.prop Q.prop
      (fun h => hPQ (Subtype.ext h))

/-! ## Theorem 7.6 converse by the printed induced four-cycle -/

private theorem direct_coordinate_forms (G : Finset α) {k : ℕ}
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
    direct_coordinate_data G hk hG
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

private theorem direct_not_adj_of_two_witnesses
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

private theorem directCliqueSum_no_induced_four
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
    exact hu C (by intro hC; exact hACne (h.trans hC.symm))
  have hAv : A ≠ v := by
    intro h
    apply hnAC
    rw [h]
    exact hv C (by intro hC; exact hACne (h.trans hC.symm))
  have hCu : C ≠ u := by
    intro h
    apply hnAC
    rw [h]
    exact (hu A (by intro hA; exact hACne (hA.trans h.symm))).symm
  have hCv : C ≠ v := by
    intro h
    apply hnAC
    rw [h]
    exact (hv A (by intro hA; exact hACne (hA.trans h.symm))).symm
  have hBu : B ≠ u := by
    intro h
    apply hnBD
    rw [h]
    exact hu D (by intro hD; exact hBDne (h.trans hD.symm))
  have hBv : B ≠ v := by
    intro h
    apply hnBD
    rw [h]
    exact hv D (by intro hD; exact hBDne (h.trans hD.symm))
  have hABside : side A = side B :=
    (hside A B hAu hAv hBu hBv hABne).mp hAB
  have hBCside : side B = side C :=
    (hside B C hBu hBv hCu hCv hBCne).mp hBC
  apply hnAC
  exact (hside A C hAu hAv hCu hCv hACne).mpr (hABside.trans hBCside)

/-! ## The direct crossing -/

private theorem direct_crossing_of_allowed_adj
    {F : Finset (Finset α)} {k : ℕ} (hF : IsShifted F k)
    {A B : ExchangeV F} {e : α} {Y X : Finset α}
    (hY : Y ∈ layerAbove F e) (hX : X ∈ layerBelow F e)
    (hYallowed : (layerAbove F e).card = 1 ∨
      Y ∉ directBarred (layerAbove F e) A.val)
    (hXallowed : (layerBelow F e).card = 1 ∨
      X ∉ directBarred (layerBelow F e) B.val)
    (hAdj : (exchangeGraph F).Adj
      ⟨Y, (Finset.mem_filter.mp hY).1⟩ ⟨X, (Finset.mem_filter.mp hX).1⟩) :
    ∃ Y X : Finset α, ∃ ξ : α,
      Y ∈ layerAbove F e ∧ X ∈ layerBelow F e ∧
      ξ ≠ e ∧ ξ ∉ Y ∧ X = insert ξ (Y.erase e) ∧
      ((layerAbove F e).card = 1 ∨
        (Y ≠ A.val ∧ ∀ (hA : A.val ∈ layerAbove F e)
          (hY : Y ∈ layerAbove F e),
          ¬ IsCliqueSum (layerAbove F e) ⟨A.val, hA⟩ ⟨Y, hY⟩)) ∧
      ((layerBelow F e).card = 1 ∨
        (X ≠ B.val ∧ ∀ (hB : B.val ∈ layerBelow F e)
          (hX : X ∈ layerBelow F e),
          ¬ IsCliqueSum (layerBelow F e) ⟨B.val, hB⟩ ⟨X, hX⟩)) := by
  obtain ⟨ξ, hξe, hξY, hform⟩ := replacement_of_adj_between_layers hF hY hX hAdj
  exact ⟨Y, X, ξ, hY, hX, hξe, hξY, hform,
    (directAllowed_iff_statement hY).mp hYallowed,
    (directAllowed_iff_statement hX).mp hXallowed⟩

private theorem not_cliqueSum_of_complete
    {L : Finset (Finset α)}
    (hcomplete : ∀ P Q : ExchangeV L, P ≠ Q → (exchangeGraph L).Adj P Q)
    {P Q : ExchangeV L} : ¬ IsCliqueSum L P Q := by
  intro hbad
  rcases hbad with ⟨_hPQ, _hP, _hQ, side,
    ⟨R, hRP, hRQ, hRt⟩, ⟨S, hSP, hSQ, hSf⟩, hside⟩
  have hRS : R ≠ S := by
    intro h
    have := congrArg side h
    simp_all
  have hadj := hcomplete R S hRS
  have hsides := (hside R S hRP hRQ hSP hSQ hRS).mp hadj
  simp_all

private theorem directCliqueSum_swap
    {L : Finset (Finset α)} {P Q : ExchangeV L}
    (h : IsCliqueSum L P Q) : IsCliqueSum L Q P := by
  rcases h with ⟨hPQ, hPu, hQu, side, htrue, hfalse, hadj⟩
  rcases htrue with ⟨T, hTP, hTQ, hTtrue⟩
  rcases hfalse with ⟨S, hSP, hSQ, hSfalse⟩
  exact ⟨hPQ.symm, hQu, hPu, fun X => !(side X),
    ⟨S, hSQ, hSP, by simp [hSfalse]⟩,
    ⟨T, hTQ, hTP, by simp [hTtrue]⟩, by
      intro A B hAQ hAP hBQ hBP hAB
      rw [hadj A B hAP hAQ hBP hBQ hAB]
      simp⟩

private theorem directCliqueSum_transport
    {L K : Finset (Finset α)} (hLK : L = K)
    {P Q : Finset α} (hPL : P ∈ L) (hQL : Q ∈ L)
    (hPK : P ∈ K) (hQK : Q ∈ K)
    (h : IsCliqueSum K ⟨P, hPK⟩ ⟨Q, hQK⟩) :
    IsCliqueSum L ⟨P, hPL⟩ ⟨Q, hQL⟩ := by
  subst K
  simpa only using h

set_option maxHeartbeats 2000000 in
/-- **Theorem 7.6, converse direction, printed route.** A shifted clique-sum is a coordinate
`yFamily`; the `directXJ` case is excluded by the induced four-cycle `ac-ad-bd-bc-ac`. -/
private theorem shifted_cliqueSum_is_yFamily_direct_aux
    {F : Finset (Finset α)} {k : ℕ} (hF : IsShifted F k)
    {u v : ExchangeV F} (hbad : IsCliqueSum F u v) :
    ∃ r s : α,
      r ∈ usedGround F ∧ r ∉ initialSegment (usedGround F) (k + 1) ∧
      s ∈ initialSegment (usedGround F) (k - 1) ∧
      F = yFamily (usedGround F) k r s := by
  classical
  have hk : 2 ≤ k := by
    by_contra h
    have hsmall : k ≤ 1 := by omega
    exact not_cliqueSum_of_complete
      (complete_of_small_ground hF (Or.inl hsmall)) hbad
  have hground : k + 2 ≤ (usedGround F).card := by
    by_contra h
    have hsmall : (usedGround F).card ≤ k + 1 := by omega
    exact not_cliqueSum_of_complete
      (complete_of_small_ground hF (Or.inr hsmall)) hbad
  rcases threeKinds_direct hF hk hground with hcomplete | hy | hj
  · exact (not_cliqueSum_of_complete hcomplete.2 hbad).elim
  · rcases hy with ⟨_hXP, _hXQ, _hXJ, r, s, hrG, hrU, hsC, hclass⟩
    exact ⟨r, s, hrG, hrU, hsC, hclass⟩
  · rcases hj with ⟨hXP, hXQ, hXJ, _hnotY, _hnotComplete⟩
    let G := usedGround F
    obtain ⟨C, a, b, c, d, hCG, hCcard, hab, hbc, hcd,
        haC, hbC, hcC, hdC, hIform, hMform, hXPform, hXQform, hXJform⟩ :=
      direct_coordinate_forms G hk (by simpa [G] using hground)
    have htwo : 2 ≤ F.card := (directCliqueSum_four_le_card hbad).trans' (by omega)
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
      apply direct_adj_of_common_core hF (by omega) hCoreCard (C := insert a C)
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
      apply direct_adj_of_common_core hF (by omega) hCoreCard (C := insert d C)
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
      apply direct_adj_of_common_core hF (by omega) hCoreCard (C := insert b C)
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
      apply direct_adj_of_common_core hF (by omega) hCoreCard (C := insert c C)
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
      apply direct_not_adj_of_two_witnesses hF hM hXJ (x := a) (i := c)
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
      apply direct_not_adj_of_two_witnesses hF hXP hXQ (x := a) (i := d)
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
    exact (directCliqueSum_no_induced_four hbad
      (show acV ≠ adV from fun h => hACADne (congrArg Subtype.val h))
      (show acV ≠ bdV from fun h => hACBDne (congrArg Subtype.val h))
      (show acV ≠ bcV from fun h => hACBCne (congrArg Subtype.val h))
      (show adV ≠ bdV from fun h => hADBDne (congrArg Subtype.val h))
      (show adV ≠ bcV from fun h => hADBCne (congrArg Subtype.val h))
      (show bdV ≠ bcV from fun h => hBDBCne (congrArg Subtype.val h))
      hACAD hADBD hBDBC hBCAC hnACBD hnADBC).elim

private def HasAllowedCrossing (F : Finset (Finset α))
    (A B : Finset α) (e : α) : Prop :=
  ∃ Y X : Finset α, ∃ ξ : α,
    Y ∈ layerAbove F e ∧ X ∈ layerBelow F e ∧
    ξ ≠ e ∧ ξ ∉ Y ∧ X = insert ξ (Y.erase e) ∧
    ((layerAbove F e).card = 1 ∨ Y ∉ directBarred (layerAbove F e) A) ∧
    ((layerBelow F e).card = 1 ∨ X ∉ directBarred (layerBelow F e) B)

/-! The following puncture is local to this direct proof.  It is used only to read a
clique-sum in a layer through the already verified punctured-ground bottom and arm lemmas. -/

private abbrev DirectPunctured (e : α) := {x : α // x ≠ e}

private def directPunctureSet (e : α) (X : Finset α) :
    Finset (DirectPunctured e) := X.subtype (fun x => x ≠ e)

private def directLiftPuncturedSet {e : α} (X : Finset (DirectPunctured e)) :
    Finset α := X.map (Function.Embedding.subtype _)

private def directPuncturedLower (F : Finset (Finset α)) (e : α) :
    Finset (Finset (DirectPunctured e)) :=
  (layerBelow F e).image (directPunctureSet e)

private def directPuncturedLink (F : Finset (Finset α)) (e : α) :
    Finset (Finset (DirectPunctured e)) :=
  (layerAbove F e).image (directPunctureSet e)

@[simp] private theorem directPuncture_lift {e : α}
    (X : Finset (DirectPunctured e)) :
    directPunctureSet e (directLiftPuncturedSet X) = X := by
  ext x
  simp [directPunctureSet, directLiftPuncturedSet, x.property]

private theorem directLift_puncture_of_notMem {e : α} {X : Finset α}
    (heX : e ∉ X) : directLiftPuncturedSet (directPunctureSet e X) = X := by
  apply Finset.subtype_map_of_mem
  intro x hx hxe
  exact heX (hxe ▸ hx)

private theorem directLift_puncture {e : α} (X : Finset α) :
    directLiftPuncturedSet (directPunctureSet e X) = X.erase e := by
  rw [show directLiftPuncturedSet (directPunctureSet e X) =
      X.filter (fun x => x ≠ e) by
    exact Finset.subtype_map (fun x => x ≠ e)]
  ext x
  simp [and_comm]

@[simp] private theorem mem_directPuncturedLower_iff
    {F : Finset (Finset α)} {e : α} {X : Finset (DirectPunctured e)} :
    X ∈ directPuncturedLower F e ↔ directLiftPuncturedSet X ∈ F := by
  constructor
  · intro hX
    obtain ⟨Y, hY, hYX⟩ := Finset.mem_image.mp hX
    have hLift : directLiftPuncturedSet X = Y := by
      rw [← hYX, directLift_puncture_of_notMem (Finset.mem_filter.mp hY).2]
    exact hLift ▸ (Finset.mem_filter.mp hY).1
  · intro hX
    apply Finset.mem_image.mpr
    refine ⟨directLiftPuncturedSet X, Finset.mem_filter.mpr ⟨hX, by
      simp [directLiftPuncturedSet]⟩, directPuncture_lift X⟩

@[simp] private theorem mem_directPuncturedLink_iff
    {F : Finset (Finset α)} {e : α} {X : Finset (DirectPunctured e)} :
    X ∈ directPuncturedLink F e ↔ insert e (directLiftPuncturedSet X) ∈ F := by
  constructor
  · intro hX
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hX
    rw [directLift_puncture, Finset.insert_erase (Finset.mem_filter.mp hY).2]
    exact (Finset.mem_filter.mp hY).1
  · intro hX
    apply Finset.mem_image.mpr
    refine ⟨insert e (directLiftPuncturedSet X),
      Finset.mem_filter.mpr ⟨hX, Finset.mem_insert_self _ _⟩, ?_⟩
    ext x
    simp [directPunctureSet, directLiftPuncturedSet, x.property]

private theorem directPuncturedLower_isShifted
    {F : Finset (Finset α)} {k : ℕ} {e : α}
    (hF : IsShifted F k) (hne : (layerBelow F e).Nonempty) :
    IsShifted (directPuncturedLower F e) k := by
  rcases hF with ⟨_hne, hcard, hshift⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨X, hX⟩ := hne
    exact ⟨directPunctureSet e X, Finset.mem_image.mpr ⟨X, hX, rfl⟩⟩
  · intro X hX
    rw [mem_directPuncturedLower_iff] at hX
    simpa [directLiftPuncturedSet] using hcard (directLiftPuncturedSet X) hX
  · intro X hX i j hjX hij hiX
    rw [mem_directPuncturedLower_iff] at hX ⊢
    have hmem := hshift (directLiftPuncturedSet X) hX i.val j.val
      (by simpa [directLiftPuncturedSet, j.property] using hjX) hij
      (by simpa [directLiftPuncturedSet, i.property] using hiX)
    convert hmem using 1
    ext x
    simp [directLiftPuncturedSet]

private theorem directPuncturedLink_isShifted
    {F : Finset (Finset α)} {k : ℕ} {e : α}
    (hF : IsShifted F k) (hne : (layerAbove F e).Nonempty) :
    IsShifted (directPuncturedLink F e) (k - 1) := by
  rcases hF with ⟨_hne, hcard, hshift⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨X, hX⟩ := hne
    exact ⟨directPunctureSet e X, Finset.mem_image.mpr ⟨X, hX, rfl⟩⟩
  · intro X hX
    rw [mem_directPuncturedLink_iff] at hX
    have h := hcard (insert e (directLiftPuncturedSet X)) hX
    have he : e ∉ directLiftPuncturedSet X := by simp [directLiftPuncturedSet]
    rw [Finset.card_insert_of_notMem he] at h
    have hlift : (directLiftPuncturedSet X).card = X.card := by
      simp [directLiftPuncturedSet]
    omega
  · intro X hX i j hjX hij hiX
    rw [mem_directPuncturedLink_iff] at hX ⊢
    have hjLift : j.val ∈ directLiftPuncturedSet X := by
      simpa [directLiftPuncturedSet, j.property] using hjX
    have hiLift : i.val ∉ directLiftPuncturedSet X := by
      simpa [directLiftPuncturedSet, i.property] using hiX
    have hmem := hshift (insert e (directLiftPuncturedSet X)) hX i.val j.val
      (Finset.mem_insert_of_mem hjLift) hij (by simp [i.property, hiLift])
    have hlift : directLiftPuncturedSet (insert i (X.erase j)) =
        insert i.val ((directLiftPuncturedSet X).erase j.val) := by
      ext x
      simp [directLiftPuncturedSet, i.property, j.property]
    rw [hlift, Finset.insert_comm e i.val]
    rw [Finset.erase_insert_of_ne (a := e) (b := j.val) (Ne.symm j.property)] at hmem
    exact hmem

private theorem directPunctured_galeLeast_lift_eq_initialSegment
    {e : α} {P : Finset (Finset (DirectPunctured e))} {G : Finset α} {k : ℕ}
    (hP : IsShifted P k) (hPG : ∀ X ∈ P, directLiftPuncturedSet X ⊆ G)
    {m : Finset (DirectPunctured e)} (hm : IsGaleLeast P m) :
    directLiftPuncturedSet m = initialSegment (G.erase e) k := by
  symm
  apply initialSegment_eq_of_subset_card_lowerClosed
  · intro x hx
    obtain ⟨xp, hxp, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_erase.mpr ⟨xp.property,
      hPG m hm.1 (Finset.mem_map.mpr ⟨xp, hxp, rfl⟩)⟩
  · simpa [directLiftPuncturedSet] using hP.2.1 m hm.1
  · intro x hx y hyG hyx
    obtain ⟨xp, hxp, rfl⟩ := Finset.mem_map.mp hx
    have hye : y ≠ e := (Finset.mem_erase.mp hyG).1
    let yp : DirectPunctured e := ⟨y, hye⟩
    have hyp : yp ∈ m := galeLeast_lowerClosed hP hm hxp hyx
    exact Finset.mem_map.mpr ⟨yp, hyp, rfl⟩

private theorem directPunctured_galeSecondLeast_lift_eq_secondInitialSegment
    {e : α} {P : Finset (Finset (DirectPunctured e))} {G : Finset α} {k : ℕ}
    (hP : IsShifted P k) (h2 : 2 ≤ P.card)
    (hPG : ∀ X ∈ P, directLiftPuncturedSet X ⊆ G)
    {m₁ m₂ : Finset (DirectPunctured e)}
    (hm₁ : IsGaleLeast P m₁) (hm₂ : IsGaleSecondLeast P m₁ m₂) :
    directLiftPuncturedSet m₂ = secondInitialSegment (G.erase e) k := by
  obtain ⟨b₁, b₂, hb₁, hb₂, i, j, hib₁, hib₂, hjb₂, hjb₁, hij,
      hb₂repr, himax, hjmin⟩ := exists_gale_bottom_pair_with_boundary hP h2
  have hm₁b₁ : m₁ = b₁ := isGaleLeast_unique hm₁ hb₁
  have hm₂b₂ : m₂ = b₂ := by
    apply isGaleSecondLeast_unique (m := m₁) hm₂
    rw [hm₁b₁]
    exact hb₂
  rw [hm₂b₂, secondInitialSegment]
  let H := G.erase e
  have hb₁init : directLiftPuncturedSet b₁ = initialSegment H k :=
    directPunctured_galeLeast_lift_eq_initialSegment hP hPG hb₁
  have hb₁card : b₁.card = k := hP.2.1 b₁ hb₁.1
  have hkpos : 0 < k := by
    rw [← hb₁card]
    exact Finset.card_pos.mpr ⟨i, hib₁⟩
  have hb₁H : directLiftPuncturedSet b₁ ⊆ H := by
    intro x hx
    obtain ⟨xp, hxp, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_erase.mpr ⟨xp.property,
      hPG b₁ hb₁.1 (Finset.mem_map.mpr ⟨xp, hxp, rfl⟩)⟩
  have hjH : j.val ∈ H := by
    have hjLift : j.val ∈ directLiftPuncturedSet b₂ :=
      Finset.mem_map.mpr ⟨j, hjb₂, rfl⟩
    exact Finset.mem_erase.mpr ⟨j.property, hPG b₂ hb₂.1 hjLift⟩
  have heraseLift :
      directLiftPuncturedSet (b₁.erase i) =
        (directLiftPuncturedSet b₁).erase i.val := by
    ext x
    simp [directLiftPuncturedSet]
  have hinsertLift :
      directLiftPuncturedSet (insert j b₁) =
        insert j.val (directLiftPuncturedSet b₁) := by
    ext x
    simp [directLiftPuncturedSet]
  have hjNotLift : j.val ∉ directLiftPuncturedSet b₁ := by
    intro hj
    obtain ⟨q, hqb₁, hqj⟩ := Finset.mem_map.mp hj
    apply hjb₁
    have hq : q = j := Subtype.ext hqj
    rwa [← hq]
  have heraseInit :
      (directLiftPuncturedSet b₁).erase i.val = initialSegment H (k - 1) := by
    symm
    apply initialSegment_eq_of_subset_card_lowerClosed
    · exact (Finset.erase_subset _ _).trans hb₁H
    · have hiLift : i.val ∈ directLiftPuncturedSet b₁ :=
        Finset.mem_map.mpr ⟨i, hib₁, rfl⟩
      rw [Finset.card_erase_of_mem hiLift]
      simp [directLiftPuncturedSet, hb₁card]
    · intro x hx y hyH hyx
      have hxLift := Finset.mem_of_mem_erase hx
      obtain ⟨xp, hxb₁, hxpval⟩ := Finset.mem_map.mp hxLift
      change xp.val = x at hxpval
      let yp : DirectPunctured e := ⟨y, (Finset.mem_erase.mp hyH).1⟩
      have hyp : yp ∈ b₁ := galeLeast_lowerClosed hP hb₁ hxb₁
        (show y < xp.val by rw [hxpval]; exact hyx)
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_map.mpr ⟨yp, hyp, rfl⟩⟩
      have hxi : xp.val ≤ i.val := himax _ hxb₁
      exact ((show y < xp.val by rw [hxpval]; exact hyx).trans_le hxi).ne
  have hinsertInit :
      insert j.val (directLiftPuncturedSet b₁) = initialSegment H (k + 1) := by
    symm
    apply initialSegment_eq_of_subset_card_lowerClosed
    · exact Finset.insert_subset hjH hb₁H
    · rw [Finset.card_insert_of_notMem hjNotLift]
      simp [directLiftPuncturedSet, hb₁card]
    · intro x hx y hyH hyx
      rcases Finset.mem_insert.mp hx with rfl | hxb₁Lift
      · let yp : DirectPunctured e := ⟨y, (Finset.mem_erase.mp hyH).1⟩
        have hyp : yp ∈ b₁ := hjmin yp hyx
        exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_map.mpr ⟨yp, hyp, rfl⟩))
      · obtain ⟨xp, hxp, hxpval⟩ := Finset.mem_map.mp hxb₁Lift
        change xp.val = x at hxpval
        let yp : DirectPunctured e := ⟨y, (Finset.mem_erase.mp hyH).1⟩
        have hyp : yp ∈ b₁ := galeLeast_lowerClosed hP hb₁ hxp
          (show y < xp.val by rw [hxpval]; exact hyx)
        exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_map.mpr ⟨yp, hyp, rfl⟩))
  have hinsertEraseLift :
      directLiftPuncturedSet (insert j (b₁.erase i)) =
        insert j.val (directLiftPuncturedSet (b₁.erase i)) := by
    ext x
    simp [directLiftPuncturedSet]
  rw [← heraseInit, ← hinsertInit, ← hb₁init, ← heraseLift, hb₂repr,
    hinsertEraseLift]
  ext x
  simp [hjNotLift, or_comm]

private theorem direct_card_puncture_symmDiff {e : α} {P Q : Finset α}
    (he : e ∈ P ↔ e ∈ Q) :
    (directPunctureSet e P ∆ directPunctureSet e Q).card = (P ∆ Q).card := by
  have hnot : e ∉ P ∆ Q := by
    intro h
    rw [Finset.mem_symmDiff] at h
    rcases h with ⟨heP, heQ⟩ | ⟨heQ, heP⟩
    · exact heQ (he.mp heP)
    · exact heP (he.mpr heQ)
  have heq : directPunctureSet e P ∆ directPunctureSet e Q =
      directPunctureSet e (P ∆ Q) := by
    ext x
    simp only [Finset.mem_symmDiff, directPunctureSet, Finset.mem_subtype]
  rw [heq]
  have hc := congrArg Finset.card (directLift_puncture_of_notMem hnot)
  simpa [directLiftPuncturedSet] using hc

private def directLowerVertexEquiv (F : Finset (Finset α)) (e : α) :
    ExchangeV (layerBelow F e) ≃ ExchangeV (directPuncturedLower F e) where
  toFun X := ⟨directPunctureSet e X.val,
    Finset.mem_image.mpr ⟨X.val, X.prop, rfl⟩⟩
  invFun X := ⟨directLiftPuncturedSet X.val, Finset.mem_filter.mpr ⟨by
    obtain ⟨Y, hY, hYX⟩ := Finset.mem_image.mp X.prop
    have heY := (Finset.mem_filter.mp hY).2
    have hLift : directLiftPuncturedSet X.val = Y := by
      rw [← hYX, directLift_puncture_of_notMem heY]
    exact hLift ▸ (Finset.mem_filter.mp hY).1, by
      simp [directLiftPuncturedSet]⟩⟩
  left_inv X := by
    apply Subtype.ext
    exact directLift_puncture_of_notMem (Finset.mem_filter.mp X.prop).2
  right_inv X := by
    apply Subtype.ext
    exact directPuncture_lift X.val

private def directLinkVertexEquiv (F : Finset (Finset α)) (e : α) :
    ExchangeV (layerAbove F e) ≃ ExchangeV (directPuncturedLink F e) where
  toFun X := ⟨directPunctureSet e X.val,
    Finset.mem_image.mpr ⟨X.val, X.prop, rfl⟩⟩
  invFun X := ⟨insert e (directLiftPuncturedSet X.val), Finset.mem_filter.mpr ⟨by
    obtain ⟨Y, hY, hYX⟩ := Finset.mem_image.mp X.prop
    have heY := (Finset.mem_filter.mp hY).2
    have hLift : insert e (directLiftPuncturedSet X.val) = Y := by
      rw [← hYX, directLift_puncture, Finset.insert_erase heY]
    exact hLift ▸ (Finset.mem_filter.mp hY).1, Finset.mem_insert_self _ _⟩⟩
  left_inv X := by
    apply Subtype.ext
    change insert e (directLiftPuncturedSet (directPunctureSet e X.val)) = X.val
    rw [directLift_puncture, Finset.insert_erase (Finset.mem_filter.mp X.prop).2]
  right_inv X := by
    apply Subtype.ext
    ext x
    simp [directPunctureSet, directLiftPuncturedSet, x.property]

private def directLowerGraphIso (F : Finset (Finset α)) (e : α) :
    exchangeGraph (layerBelow F e) ≃g exchangeGraph (directPuncturedLower F e) where
  toEquiv := directLowerVertexEquiv F e
  map_rel_iff' := by
    intro P Q
    simp only [exchangeGraph, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hne, hcard⟩
      refine ⟨by simpa using hne, ?_⟩
      dsimp only [directLowerVertexEquiv] at hcard
      change ((directPunctureSet e P.val ∆ directPunctureSet e Q.val).card = 2 ∨
        (directPunctureSet e Q.val ∆ directPunctureSet e P.val).card = 2) at hcard
      rw [direct_card_puncture_symmDiff,
        direct_card_puncture_symmDiff] at hcard
      · exact hcard
      · exact iff_of_false (Finset.mem_filter.mp Q.prop).2
          (Finset.mem_filter.mp P.prop).2
      · exact iff_of_false (Finset.mem_filter.mp P.prop).2
          (Finset.mem_filter.mp Q.prop).2
    · rintro ⟨hne, hcard⟩
      refine ⟨by simpa using hne, ?_⟩
      dsimp only [directLowerVertexEquiv]
      change ((directPunctureSet e P.val ∆ directPunctureSet e Q.val).card = 2 ∨
        (directPunctureSet e Q.val ∆ directPunctureSet e P.val).card = 2)
      rw [direct_card_puncture_symmDiff,
        direct_card_puncture_symmDiff]
      · exact hcard
      · exact iff_of_false (Finset.mem_filter.mp Q.prop).2
          (Finset.mem_filter.mp P.prop).2
      · exact iff_of_false (Finset.mem_filter.mp P.prop).2
          (Finset.mem_filter.mp Q.prop).2

private def directLinkGraphIso (F : Finset (Finset α)) (e : α) :
    exchangeGraph (layerAbove F e) ≃g exchangeGraph (directPuncturedLink F e) where
  toEquiv := directLinkVertexEquiv F e
  map_rel_iff' := by
    intro P Q
    simp only [exchangeGraph, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hne, hcard⟩
      refine ⟨by simpa using hne, ?_⟩
      dsimp only [directLinkVertexEquiv] at hcard
      change ((directPunctureSet e P.val ∆ directPunctureSet e Q.val).card = 2 ∨
        (directPunctureSet e Q.val ∆ directPunctureSet e P.val).card = 2) at hcard
      rw [direct_card_puncture_symmDiff,
        direct_card_puncture_symmDiff] at hcard
      · exact hcard
      · exact iff_of_true (Finset.mem_filter.mp Q.prop).2
          (Finset.mem_filter.mp P.prop).2
      · exact iff_of_true (Finset.mem_filter.mp P.prop).2
          (Finset.mem_filter.mp Q.prop).2
    · rintro ⟨hne, hcard⟩
      refine ⟨by simpa using hne, ?_⟩
      dsimp only [directLinkVertexEquiv]
      change ((directPunctureSet e P.val ∆ directPunctureSet e Q.val).card = 2 ∨
        (directPunctureSet e Q.val ∆ directPunctureSet e P.val).card = 2)
      rw [direct_card_puncture_symmDiff,
        direct_card_puncture_symmDiff]
      · exact hcard
      · exact iff_of_true (Finset.mem_filter.mp Q.prop).2
          (Finset.mem_filter.mp P.prop).2
      · exact iff_of_true (Finset.mem_filter.mp P.prop).2
          (Finset.mem_filter.mp Q.prop).2

/-- In a shifted clique-sum, the printed Y-family classification identifies the universal pair.
The only universal vertices of the classified Y-family are its two stem vertices: this follows
from the explicit clique-sum supplied by `yFamily_isCliqueSum`, whose two nonempty arms have no
edges between them. -/
private theorem direct_shiftedCliqueSum_pair_is_stem
    {P : Finset (Finset α)} {k : ℕ} (hP : IsShifted P k)
    {u v : ExchangeV P} (hbad : IsCliqueSum P u v) :
    ({u.val, v.val} : Finset (Finset α)) =
      {initialSegment (usedGround P) k, secondInitialSegment (usedGround P) k} := by
  classical
  obtain ⟨r, s, hrG, hrU, hsC, hclass⟩ :=
    shifted_cliqueSum_is_yFamily_direct_aux hP hbad
  obtain ⟨hIY, hMY, hcanonY, _hPne, _hQne, _hdisj, _harms, _hadj⟩ :=
    yFamily_isCliqueSum hrG hrU hsC
  let I := initialSegment (usedGround P) k
  let M := secondInitialSegment (usedGround P) k
  have hIP : I ∈ P := hclass.symm ▸ hIY
  have hMP : M ∈ P := hclass.symm ▸ hMY
  let iV : ExchangeV P := ⟨I, hIP⟩
  let mV : ExchangeV P := ⟨M, hMP⟩
  have hcanonP : IsCliqueSum P iV mV :=
    directCliqueSum_transport hclass hIP hMP hIY hMY hcanonY
  have hu := directCliqueSum_universal_eq_endpoint hcanonP hbad.2.1
  have hv := directCliqueSum_universal_eq_endpoint hcanonP hbad.2.2.1
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact (hbad.1 (hu.trans hv.symm)).elim
  · have huv : u.val = I := congrArg Subtype.val hu
    have hvv : v.val = M := congrArg Subtype.val hv
    simpa [I, M, huv, hvv]
  · have huv : u.val = M := congrArg Subtype.val hu
    have hvv : v.val = I := congrArg Subtype.val hv
    ext X
    simp [I, M, huv, hvv, or_comm]
  · exact (hbad.1 (hu.trans hv.symm)).elim

private theorem direct_lower_clique_pair_is_bottom
    {F : Finset (Finset α)} {k : ℕ} (hF : IsShifted F k) {e : α}
    {P Q : ExchangeV (layerBelow F e)} (hbad : IsCliqueSum (layerBelow F e) P Q) :
    ({P.val, Q.val} : Finset (Finset α)) =
      {initialSegment ((usedGround F).erase e) k,
        secondInitialSegment ((usedGround F).erase e) k} := by
  have hne : (layerBelow F e).Nonempty := ⟨P.val, P.prop⟩
  let PP := directPuncturedLower F e
  have hPshift : IsShifted PP k := directPuncturedLower_isShifted hF hne
  let p := directLowerVertexEquiv F e P
  let q := directLowerVertexEquiv F e Q
  have hbadP : IsCliqueSum PP p q := by
    exact isCliqueSum_map_iso (directLowerGraphIso F e) hbad
  have htwo : 2 ≤ PP.card := (directCliqueSum_four_le_card hbadP).trans' (by omega)
  have hPG : ∀ X ∈ PP, directLiftPuncturedSet X ⊆ usedGround F := by
    intro X hX x hx
    rw [usedGround, Finset.mem_biUnion]
    exact ⟨directLiftPuncturedSet X,
      mem_directPuncturedLower_iff.mp hX, hx⟩
  obtain ⟨m₁, m₂, hm₁, hm₂, _hm₁m₂⟩ :=
    exists_adjacent_gale_bottom_pair hPshift htwo
  have hm₁eq : m₁ = initialSegment (usedGround PP) k :=
    galeLeast_eq_initialSegment hPshift hm₁
  have hm₂eq : m₂ = secondInitialSegment (usedGround PP) k :=
    galeSecondLeast_eq_secondInitialSegment hPshift htwo hm₁ hm₂
  have hIlift : directLiftPuncturedSet (initialSegment (usedGround PP) k) =
      initialSegment ((usedGround F).erase e) k := by
    rw [← hm₁eq]
    exact directPunctured_galeLeast_lift_eq_initialSegment hPshift hPG hm₁
  have hMlift : directLiftPuncturedSet (secondInitialSegment (usedGround PP) k) =
      secondInitialSegment ((usedGround F).erase e) k := by
    rw [← hm₂eq]
    exact directPunctured_galeSecondLeast_lift_eq_secondInitialSegment
      hPshift htwo hPG hm₁ hm₂
  have hpq := direct_shiftedCliqueSum_pair_is_stem hPshift hbadP
  have hliftPair := congrArg
    (Finset.image (fun X => directLiftPuncturedSet X)) hpq
  have hPlift : directLiftPuncturedSet p.val = P.val :=
    directLift_puncture_of_notMem (Finset.mem_filter.mp P.prop).2
  have hQlift : directLiftPuncturedSet q.val = Q.val :=
    directLift_puncture_of_notMem (Finset.mem_filter.mp Q.prop).2
  simpa [hPlift, hQlift, hIlift, hMlift] using hliftPair

private theorem direct_link_clique_pair_is_bottom
    {F : Finset (Finset α)} {k : ℕ} (hF : IsShifted F k) {e : α}
    {P Q : ExchangeV (layerAbove F e)} (hbad : IsCliqueSum (layerAbove F e) P Q) :
    ({P.val, Q.val} : Finset (Finset α)) =
      {insert e (initialSegment ((usedGround F).erase e) (k - 1)),
        insert e (secondInitialSegment ((usedGround F).erase e) (k - 1))} := by
  have hne : (layerAbove F e).Nonempty := ⟨P.val, P.prop⟩
  let PP := directPuncturedLink F e
  have hPshift : IsShifted PP (k - 1) := directPuncturedLink_isShifted hF hne
  let p := directLinkVertexEquiv F e P
  let q := directLinkVertexEquiv F e Q
  have hbadP : IsCliqueSum PP p q := by
    exact isCliqueSum_map_iso (directLinkGraphIso F e) hbad
  have htwo : 2 ≤ PP.card := (directCliqueSum_four_le_card hbadP).trans' (by omega)
  have hPG : ∀ X ∈ PP, directLiftPuncturedSet X ⊆ usedGround F := by
    intro X hX x hx
    have hmem := mem_directPuncturedLink_iff.mp hX
    exact mem_usedGround_direct hmem (Finset.mem_insert_of_mem hx)
  obtain ⟨m₁, m₂, hm₁, hm₂, _hm₁m₂⟩ :=
    exists_adjacent_gale_bottom_pair hPshift htwo
  have hm₁eq : m₁ = initialSegment (usedGround PP) (k - 1) :=
    galeLeast_eq_initialSegment hPshift hm₁
  have hm₂eq : m₂ = secondInitialSegment (usedGround PP) (k - 1) :=
    galeSecondLeast_eq_secondInitialSegment hPshift htwo hm₁ hm₂
  have hIlift : directLiftPuncturedSet (initialSegment (usedGround PP) (k - 1)) =
      initialSegment ((usedGround F).erase e) (k - 1) := by
    rw [← hm₁eq]
    exact directPunctured_galeLeast_lift_eq_initialSegment hPshift hPG hm₁
  have hMlift :
      directLiftPuncturedSet (secondInitialSegment (usedGround PP) (k - 1)) =
        secondInitialSegment ((usedGround F).erase e) (k - 1) := by
    rw [← hm₂eq]
    exact directPunctured_galeSecondLeast_lift_eq_secondInitialSegment
      hPshift htwo hPG hm₁ hm₂
  have lift_raw (R : ExchangeV (layerAbove F e)) :
      insert e (directLiftPuncturedSet (directLinkVertexEquiv F e R).val) = R.val := by
    change insert e (directLiftPuncturedSet (directPunctureSet e R.val)) = R.val
    rw [directLift_puncture, Finset.insert_erase (Finset.mem_filter.mp R.prop).2]
  have hpq := direct_shiftedCliqueSum_pair_is_stem hPshift hbadP
  have hliftPair := congrArg
    (Finset.image (fun X => insert e (directLiftPuncturedSet X))) hpq
  simpa [p, q, lift_raw, hIlift, hMlift] using hliftPair

/-- Safe transport of the direct Y-family classification from a punctured ordered type back to
the ambient ground.  The canonical stem is obtained from an independently chosen Gale-bottom pair,
not from the old clique-sum universal-pair chain. -/
private theorem directPunctured_cliqueSum_lift_eq_yFamily
    {e : α} {P : Finset (Finset (DirectPunctured e))} {H : Finset α} {k : ℕ}
    (hP : IsShifted P k) (hPH : ∀ X ∈ P, directLiftPuncturedSet X ⊆ H)
    (heH : e ∉ H) {u v : ExchangeV P} (hbad : IsCliqueSum P u v) :
    ∃ r s : DirectPunctured e,
      r.val ∈ H ∧ r.val ∉ initialSegment H (k + 1) ∧
      s.val ∈ initialSegment H (k - 1) ∧
      P.image directLiftPuncturedSet = yFamily H k r.val s.val := by
  classical
  let GP := usedGround P
  let C₀ := initialSegment GP (k - 1)
  let U₀ := initialSegment GP (k + 1)
  let C := initialSegment H (k - 1)
  let U := initialSegment H (k + 1)
  have htwo : 2 ≤ P.card := (directCliqueSum_four_le_card hbad).trans' (by omega)
  obtain ⟨m₁, m₂, hm₁, hm₂, _hm₁m₂⟩ :=
    exists_adjacent_gale_bottom_pair hP htwo
  have hm₁eq : m₁ = initialSegment GP k := by
    simpa [GP] using galeLeast_eq_initialSegment hP hm₁
  have hm₂eq : m₂ = secondInitialSegment GP k := by
    simpa [GP] using galeSecondLeast_eq_secondInitialSegment hP htwo hm₁ hm₂
  have hInitLift :
      directLiftPuncturedSet (initialSegment GP k) = initialSegment H k := by
    rw [← hm₁eq]
    simpa [Finset.erase_eq_of_notMem heH] using
      directPunctured_galeLeast_lift_eq_initialSegment hP hPH hm₁
  have hSecondLift :
      directLiftPuncturedSet (secondInitialSegment GP k) = secondInitialSegment H k := by
    rw [← hm₂eq]
    simpa [Finset.erase_eq_of_notMem heH] using
      directPunctured_galeSecondLeast_lift_eq_secondInitialSegment hP htwo hPH hm₁ hm₂
  have hLiftInter (A B : Finset (DirectPunctured e)) :
      directLiftPuncturedSet (A ∩ B) =
        directLiftPuncturedSet A ∩ directLiftPuncturedSet B := by
    ext x
    by_cases hxe : x = e
    · subst x
      simp [directLiftPuncturedSet]
    · simp [directLiftPuncturedSet, hxe]
  have hLiftUnion (A B : Finset (DirectPunctured e)) :
      directLiftPuncturedSet (A ∪ B) =
        directLiftPuncturedSet A ∪ directLiftPuncturedSet B := by
    ext x
    by_cases hxe : x = e
    · subst x
      simp [directLiftPuncturedSet]
    · simp [directLiftPuncturedSet, hxe]
  have val_mem_lift_iff (a : DirectPunctured e) (X : Finset (DirectPunctured e)) :
      a.val ∈ directLiftPuncturedSet X ↔ a ∈ X := by
    constructor
    · intro h
      obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp h
      have : b = a := Subtype.ext hba
      simpa [this] using hb
    · intro ha
      exact Finset.mem_map.mpr ⟨a, ha, rfl⟩
  have hCLift : directLiftPuncturedSet C₀ = C := by
    calc
      directLiftPuncturedSet C₀ =
          directLiftPuncturedSet
            (initialSegment GP k ∩ secondInitialSegment GP k) := by
              rw [initialSegment_inter_secondInitialSegment]
      _ = directLiftPuncturedSet (initialSegment GP k) ∩
          directLiftPuncturedSet (secondInitialSegment GP k) := hLiftInter _ _
      _ = initialSegment H k ∩ secondInitialSegment H k := by
        rw [hInitLift, hSecondLift]
      _ = C := initialSegment_inter_secondInitialSegment H k
  have hULift : directLiftPuncturedSet U₀ = U := by
    calc
      directLiftPuncturedSet U₀ =
          directLiftPuncturedSet
            (initialSegment GP k ∪ secondInitialSegment GP k) := by
              rw [initialSegment_union_secondInitialSegment]
      _ = directLiftPuncturedSet (initialSegment GP k) ∪
          directLiftPuncturedSet (secondInitialSegment GP k) := hLiftUnion _ _
      _ = initialSegment H k ∪ secondInitialSegment H k := by
        rw [hInitLift, hSecondLift]
      _ = U := initialSegment_union_secondInitialSegment H k
  have hCsubU : C ⊆ U := initialSegment_mono H (by omega)
  obtain ⟨r, s, hrGP, hrU₀, hsC₀, hclass⟩ :=
    shifted_cliqueSum_is_yFamily_direct_aux hP hbad
  change r ∈ GP at hrGP
  change r ∉ U₀ at hrU₀
  change s ∈ C₀ at hsC₀
  change P = yFamily GP k r s at hclass
  have usedValMemH : ∀ {a : DirectPunctured e}, a ∈ GP → a.val ∈ H := by
    intro a ha
    change a ∈ usedGround P at ha
    rw [usedGround, Finset.mem_biUnion] at ha
    obtain ⟨X, hXP, haX⟩ := ha
    exact hPH X hXP (Finset.mem_map.mpr ⟨a, haX, rfl⟩)
  have hrH : r.val ∈ H := usedValMemH hrGP
  have hrU : r.val ∉ U := by
    intro hr
    have : r.val ∈ directLiftPuncturedSet U₀ := hULift.symm ▸ hr
    exact hrU₀ ((val_mem_lift_iff r U₀).mp this)
  have hsC : s.val ∈ C := by
    rw [← hCLift]
    exact Finset.mem_map.mpr ⟨s, hsC₀, rfl⟩
  refine ⟨r, s, hrH, hrU, hsC, ?_⟩
  apply Finset.Subset.antisymm
  · intro X hX
    obtain ⟨Xp, hXpP, rfl⟩ := Finset.mem_image.mp hX
    rw [hclass] at hXpP
    rcases Finset.mem_union.mp hXpP with hcenterOrP | hQ
    · rcases Finset.mem_union.mp hcenterOrP with hcenter | hOuter
      · rcases Finset.mem_insert.mp hcenter with hInit | hSecond
        · have hEq : Xp = initialSegment GP k := hInit
          rw [hEq, hInitLift, yFamily]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
        · have hEq : Xp = secondInitialSegment GP k := by simpa using hSecond
          rw [hEq, hSecondLift, yFamily]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
      · rw [yOuterArm] at hOuter
        obtain ⟨a, haSource, rfl⟩ := Finset.mem_image.mp hOuter
        obtain ⟨haGP, haU₀, har⟩ := Finset.mem_filter.mp haSource
        have haH : a.val ∈ H := usedValMemH haGP
        have haU : a.val ∉ U := by
          intro ha
          have : a.val ∈ directLiftPuncturedSet U₀ := hULift.symm ▸ ha
          exact haU₀ ((val_mem_lift_iff a U₀).mp this)
        have hLift : directLiftPuncturedSet (insert a C₀) = insert a.val C := by
          ext x
          rw [← hCLift]
          simp [directLiftPuncturedSet]
        rw [hLift, yFamily]
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        rw [yOuterArm]
        exact Finset.mem_image.mpr
          ⟨a.val, Finset.mem_filter.mpr ⟨haH, haU, har⟩, rfl⟩
    · rw [yInnerArm] at hQ
      obtain ⟨i, hiSource, rfl⟩ := Finset.mem_image.mp hQ
      obtain ⟨hiC₀, hsi⟩ := Finset.mem_filter.mp hiSource
      have hiC : i.val ∈ C := by
        rw [← hCLift]
        exact Finset.mem_map.mpr ⟨i, hiC₀, rfl⟩
      have hLift : directLiftPuncturedSet (U₀.erase i) = U.erase i.val := by
        ext x
        rw [← hULift]
        simp [directLiftPuncturedSet]
      rw [hLift, yFamily]
      apply Finset.mem_union_right
      rw [yInnerArm]
      exact Finset.mem_image.mpr
        ⟨i.val, Finset.mem_filter.mpr ⟨hiC, hsi⟩, rfl⟩
  · intro X hX
    rw [yFamily] at hX
    rcases Finset.mem_union.mp hX with hcenterOrP | hQ
    · rcases Finset.mem_union.mp hcenterOrP with hcenter | hOuter
      · rcases Finset.mem_insert.mp hcenter with hInit | hSecond
        · apply Finset.mem_image.mpr
          refine ⟨initialSegment GP k, ?_, ?_⟩
          · rw [hclass, yFamily]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
          · exact hInitLift.trans hInit.symm
        · have hSecond' : X = secondInitialSegment H k := by simpa using hSecond
          apply Finset.mem_image.mpr
          refine ⟨secondInitialSegment GP k, ?_, ?_⟩
          · rw [hclass, yFamily]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
          · exact hSecondLift.trans hSecond'.symm
      · rw [yOuterArm] at hOuter
        obtain ⟨a, haSource, rfl⟩ := Finset.mem_image.mp hOuter
        obtain ⟨haH, haU, har⟩ := Finset.mem_filter.mp haSource
        let ap : DirectPunctured e := ⟨a, fun hae => heH (hae ▸ haH)⟩
        have hapLe : ap ≤ r := har
        have hrSet : insert r C₀ ∈ P := by
          rw [hclass, yFamily]
          apply Finset.mem_union_left
          apply Finset.mem_union_right
          rw [yOuterArm]
          exact Finset.mem_image.mpr
            ⟨r, Finset.mem_filter.mpr ⟨hrGP, hrU₀, le_rfl⟩, rfl⟩
        have hrC₀ : r ∉ C₀ := by
          intro hrC
          have hrValC : r.val ∈ C := hCLift ▸ (val_mem_lift_iff r C₀).mpr hrC
          exact hrU (hCsubU hrValC)
        have hapC₀ : ap ∉ C₀ := by
          intro haC
          have haValC : ap.val ∈ C := hCLift ▸ (val_mem_lift_iff ap C₀).mpr haC
          exact haU (hCsubU haValC)
        have hapSet : insert ap C₀ ∈ P := by
          by_cases hEq : ap = r
          · simpa [hEq] using hrSet
          · exact outerArm_down_closed hP hrSet hrC₀ hapC₀
              (lt_of_le_of_ne hapLe hEq)
        apply Finset.mem_image.mpr
        refine ⟨insert ap C₀, hapSet, ?_⟩
        calc
          directLiftPuncturedSet (insert ap C₀) =
              insert ap.val (directLiftPuncturedSet C₀) := by
                ext x
                simp [directLiftPuncturedSet]
          _ = insert a C := by rw [hCLift]
    · rw [yInnerArm] at hQ
      obtain ⟨i, hiSource, rfl⟩ := Finset.mem_image.mp hQ
      obtain ⟨hiC, hsi⟩ := Finset.mem_filter.mp hiSource
      have hiH : i ∈ H := initialSegment_subset H (k + 1) (hCsubU hiC)
      let ip : DirectPunctured e := ⟨i, fun hie => heH (hie ▸ hiH)⟩
      have hipC₀ : ip ∈ C₀ := by
        have : i ∈ directLiftPuncturedSet C₀ := hCLift.symm ▸ hiC
        exact (val_mem_lift_iff ip C₀).mp this
      have hsSet : U₀.erase s ∈ P := by
        rw [hclass, yFamily]
        apply Finset.mem_union_right
        rw [yInnerArm]
        exact Finset.mem_image.mpr
          ⟨s, Finset.mem_filter.mpr ⟨hsC₀, le_rfl⟩, rfl⟩
      have hipSet : U₀.erase ip ∈ P := by
        by_cases hEq : s = ip
        · simpa [hEq] using hsSet
        · exact innerArm_up_closed hP hsSet
            (initialSegment_mono GP (by omega) hsC₀)
            (initialSegment_mono GP (by omega) hipC₀)
            (lt_of_le_of_ne hsi hEq)
      apply Finset.mem_image.mpr
      refine ⟨U₀.erase ip, hipSet, ?_⟩
      calc
        directLiftPuncturedSet (U₀.erase ip) =
            (directLiftPuncturedSet U₀).erase ip.val := by
              ext x
              simp [directLiftPuncturedSet]
        _ = U.erase i := by rw [hULift]

private theorem direct_layerBelow_cliqueSum_yFamily_row
    {F : Finset (Finset α)} {k : ℕ} {e : α}
    (hF : IsShifted F k) (hne : (layerBelow F e).Nonempty)
    {u v : ExchangeV (directPuncturedLower F e)}
    (hbad : IsCliqueSum (directPuncturedLower F e) u v) :
    ∃ r s : DirectPunctured e,
      r.val ∈ (usedGround F).erase e ∧
      r.val ∉ initialSegment ((usedGround F).erase e) (k + 1) ∧
      s.val ∈ initialSegment ((usedGround F).erase e) (k - 1) ∧
      layerBelow F e =
        yFamily ((usedGround F).erase e) k r.val s.val := by
  let H := (usedGround F).erase e
  have hP := directPuncturedLower_isShifted hF hne
  have hPH : ∀ X ∈ directPuncturedLower F e, directLiftPuncturedSet X ⊆ H := by
    intro X hX x hx
    apply Finset.mem_erase.mpr
    refine ⟨?_, ?_⟩
    · obtain ⟨xp, _hxp, hval⟩ := Finset.mem_map.mp hx
      exact hval ▸ xp.property
    · rw [usedGround, Finset.mem_biUnion]
      exact ⟨directLiftPuncturedSet X, mem_directPuncturedLower_iff.mp hX, hx⟩
  obtain ⟨r, s, hrH, hrU, hsC, hclass⟩ :=
    directPunctured_cliqueSum_lift_eq_yFamily
      hP hPH (Finset.notMem_erase _ _) hbad
  refine ⟨r, s, hrH, hrU, hsC, ?_⟩
  change layerBelow F e = yFamily H k r.val s.val
  rw [← hclass]
  ext X
  constructor
  · intro hX
    apply Finset.mem_image.mpr
    refine ⟨directPunctureSet e X, ?_, ?_⟩
    · apply Finset.mem_image.mpr
      exact ⟨X, hX, rfl⟩
    · exact directLift_puncture_of_notMem (Finset.mem_filter.mp hX).2
  · intro hX
    obtain ⟨Xp, hXp, rfl⟩ := Finset.mem_image.mp hX
    exact Finset.mem_filter.mpr
      ⟨mem_directPuncturedLower_iff.mp hXp, by simp [directLiftPuncturedSet]⟩

private theorem direct_link_cliqueSum_yFamily_row
    {F : Finset (Finset α)} {k : ℕ} {e : α}
    (hF : IsShifted F k) (hne : (layerAbove F e).Nonempty)
    {u v : ExchangeV (directPuncturedLink F e)}
    (hbad : IsCliqueSum (directPuncturedLink F e) u v) :
    ∃ r s : DirectPunctured e,
      r.val ∈ (usedGround F).erase e ∧
      r.val ∉ initialSegment ((usedGround F).erase e) k ∧
      s.val ∈ initialSegment ((usedGround F).erase e) (k - 2) ∧
      layerAbove F e =
        (yFamily ((usedGround F).erase e) (k - 1) r.val s.val).image
          (fun X => insert e X) := by
  let H := (usedGround F).erase e
  have hP := directPuncturedLink_isShifted hF hne
  have hPH : ∀ X ∈ directPuncturedLink F e, directLiftPuncturedSet X ⊆ H := by
    intro X hX x hx
    apply Finset.mem_erase.mpr
    refine ⟨?_, ?_⟩
    · obtain ⟨xp, _hxp, hval⟩ := Finset.mem_map.mp hx
      exact hval ▸ xp.property
    · rw [usedGround, Finset.mem_biUnion]
      exact ⟨insert e (directLiftPuncturedSet X),
        mem_directPuncturedLink_iff.mp hX, Finset.mem_insert_of_mem hx⟩
  obtain ⟨r, s, hrH, hrU, hsC, hclass⟩ :=
    directPunctured_cliqueSum_lift_eq_yFamily
      hP hPH (Finset.notMem_erase _ _) hbad
  have hk : 2 ≤ k := by
    have hslt : groundRank H s.val < k - 1 - 1 := (Finset.mem_filter.mp hsC).2
    omega
  have hrU' : r.val ∉ initialSegment H k := by
    have harith : k - 1 + 1 = k := by omega
    rwa [harith] at hrU
  have hsC' : s.val ∈ initialSegment H (k - 2) := by
    have harith : k - 1 - 1 = k - 2 := by omega
    rwa [harith] at hsC
  refine ⟨r, s, hrH, hrU', hsC', ?_⟩
  change layerAbove F e =
    (yFamily H (k - 1) r.val s.val).image fun X => insert e X
  rw [← hclass]
  ext X
  constructor
  · intro hX
    apply Finset.mem_image.mpr
    refine ⟨directLiftPuncturedSet (directPunctureSet e X), ?_, ?_⟩
    · apply Finset.mem_image.mpr
      exact ⟨directPunctureSet e X, Finset.mem_image.mpr ⟨X, hX, rfl⟩, rfl⟩
    · rw [directLift_puncture, Finset.insert_erase (Finset.mem_filter.mp hX).2]
  · intro hX
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨Xp, hXp, rfl⟩ := Finset.mem_image.mp hY
    exact Finset.mem_filter.mpr
      ⟨mem_directPuncturedLink_iff.mp hXp, Finset.mem_insert_self _ _⟩

private theorem directBarred_eq_endpoint_or_pair
    {L : Finset (Finset α)} {A : Finset α} (hA : A ∈ L)
    {P Q : Finset α}
    (hpair : ∀ (hY : Finset α) (hYmem : hY ∈ L),
      IsCliqueSum L ⟨A, hA⟩ ⟨hY, hYmem⟩ →
        ({A, hY} : Finset (Finset α)) = {P, Q}) :
    directBarred L A = {A} ∨ directBarred L A = {P, Q} := by
  by_cases hp : ∃ (Y : Finset α) (hY : Y ∈ L),
      IsCliqueSum L ⟨A, hA⟩ ⟨Y, hY⟩
  · obtain ⟨Y, hY, hbadY⟩ := hp
    right
    rw [← hpair Y hY hbadY]
    apply Finset.Subset.antisymm
    · intro X hX
      rcases (mem_directBarred_iff.mp hX).2 with rfl | ⟨hA', hX', hbadX⟩
      · simp
      · have hEq : (⟨X, hX'⟩ : ExchangeV L) = ⟨Y, hY⟩ :=
          directCliqueSum_second_unique hbadX hbadY
        have : X = Y := congrArg Subtype.val hEq
        simp [this]
    · intro X hX
      rcases Finset.mem_insert.mp hX with rfl | hX
      · exact mem_directBarred_iff.mpr ⟨hA, Or.inl rfl⟩
      · have hXY : X = Y := by simpa using hX
        subst X
        exact mem_directBarred_iff.mpr ⟨hY, Or.inr ⟨hA, hY, hbadY⟩⟩
  · left
    apply Finset.Subset.antisymm
    · intro X hX
      rcases (mem_directBarred_iff.mp hX).2 with rfl | ⟨hA', hX', hbadX⟩
      · simp
      · exact (hp ⟨X, hX', hbadX⟩).elim
    · intro X hX
      have : X = A := by simpa using hX
      subst X
      exact mem_directBarred_iff.mpr ⟨hA, Or.inl rfl⟩

private theorem direct_five_path_selection
    {W N : Type*} [DecidableEq W] [DecidableEq N]
    (barW : Finset W) (barN : Finset N) (endW : W) (endN : N)
    (u₁ u₂ u₃ : W) (v₁ v₂ : N) (R : W → N → Prop)
    (hu₁u₂ : u₁ ≠ u₂) (hu₁u₃ : u₁ ≠ u₃) (hu₂u₃ : u₂ ≠ u₃)
    (hv₁v₂ : v₁ ≠ v₂)
    (hbarW : barW = {endW} ∨ barW = {u₂, u₃})
    (hbarN : barN = {endN} ∨ barN = {v₁, v₂})
    (h₁₁ : R u₁ v₁) (h₂₁ : R u₂ v₁)
    (h₂₂ : R u₂ v₂) (h₃₂ : R u₃ v₂)
    (rescueN : barN = {v₁, v₂} →
      ∃ v, v ∉ barN ∧ R u₁ v ∧ R u₃ v)
    (rescueW : barW = {u₂, u₃} → barN = {endN} → v₁ = endN →
      ∃ u, u ∉ barW ∧ R u v₂) :
    ∃ u v, u ∉ barW ∧ v ∉ barN ∧ R u v := by
  rcases hbarW with hWs | hWp
  · rcases hbarN with hNs | hNp
    · by_cases hv : v₁ = endN
      · have hv₂ : v₂ ≠ endN := fun h => hv₁v₂ (hv.trans h.symm)
        by_cases hu : u₂ = endW
        · refine ⟨u₃, v₂, ?_, ?_, h₃₂⟩
          · rw [hWs]
            simpa using fun h => hu₂u₃ (hu.trans h.symm)
          · rw [hNs]
            simpa
        · refine ⟨u₂, v₂, ?_, ?_, h₂₂⟩ <;> simp [hWs, hNs, hu, hv₂]
      · by_cases hu : u₁ = endW
        · refine ⟨u₂, v₁, ?_, ?_, h₂₁⟩
          · rw [hWs]
            simpa using fun h => hu₁u₂ (hu.trans h.symm)
          · rw [hNs]
            simpa
        · refine ⟨u₁, v₁, ?_, ?_, h₁₁⟩ <;> simp [hWs, hNs, hu, hv]
    · obtain ⟨v, hvout, hu₁v, hu₃v⟩ := rescueN hNp
      by_cases hu : u₁ = endW
      · refine ⟨u₃, v, ?_, hvout, hu₃v⟩
        rw [hWs]
        simpa using fun h => hu₁u₃ (hu.trans h.symm)
      · refine ⟨u₁, v, ?_, hvout, hu₁v⟩
        rw [hWs]
        simpa
  · have hu₁out : u₁ ∉ barW := by
      rw [hWp]
      simp [hu₁u₂, hu₁u₃]
    rcases hbarN with hNs | hNp
    · by_cases hv : v₁ = endN
      · obtain ⟨u, huout, huv₂⟩ := rescueW hWp hNs hv
        refine ⟨u, v₂, huout, ?_, huv₂⟩
        rw [hNs]
        simpa using fun h => hv₁v₂ (hv.trans h.symm)
      · refine ⟨u₁, v₁, hu₁out, ?_, h₁₁⟩
        rw [hNs]
        simpa
    · obtain ⟨v, hvout, hu₁v, _hu₃v⟩ := rescueN hNp
      exact ⟨u₁, v, hu₁out, hvout, hu₁v⟩

private theorem direct_cliqueSum_of_barred_pair
    {L : Finset (Finset α)} {A P Q : Finset α}
    (hA : A ∈ L) (hP : P ∈ L) (hQ : Q ∈ L) (hPQ : P ≠ Q)
    (hbar : directBarred L A = {P, Q}) :
    IsCliqueSum L ⟨P, hP⟩ ⟨Q, hQ⟩ := by
  have hAbar : A ∈ directBarred L A :=
    mem_directBarred_iff.mpr ⟨hA, Or.inl rfl⟩
  rw [hbar] at hAbar
  rcases Finset.mem_insert.mp hAbar with hAP | hAQ
  · have hQbar : Q ∈ directBarred L A := by rw [hbar]; simp
    rcases (mem_directBarred_iff.mp hQbar).2 with hQA | ⟨hA', hQ', hbad⟩
    · exact (hPQ (hAP.symm.trans hQA.symm)).elim
    · simpa [hAP] using hbad
  · have hAQ' : A = Q := by simpa using hAQ
    have hPbar : P ∈ directBarred L A := by rw [hbar]; simp
    rcases (mem_directBarred_iff.mp hPbar).2 with hPA | ⟨hA', hP', hbad⟩
    · exact (hPQ (hPA.trans hAQ')).elim
    · have hswap := directCliqueSum_swap hbad
      simpa [hAQ'] using hswap
private theorem direct_yFamily_crossing
    {F : Finset (Finset α)} {k : ℕ} (hF : IsShifted F k)
    {A B : ExchangeV F} (hnotexc : ¬ IsCliqueSum F A B)
    {e : α} (heA : e ∈ A.val) (heB : e ∉ B.val)
    (hk : 2 ≤ k) (hground : k + 2 ≤ (usedGround F).card)
    {r s : α} (hrG : r ∈ usedGround F)
    (hrU : r ∉ initialSegment (usedGround F) (k + 1))
    (hsC : s ∈ initialSegment (usedGround F) (k - 1))
    (hclass : F = yFamily (usedGround F) k r s) :
    HasAllowedCrossing F A.val B.val e := by
  classical
  let G := usedGround F
  let C := initialSegment G (k - 1)
  let I := initialSegment G k
  let M := secondInitialSegment G k
  let U := initialSegment G (k + 1)
  have hgroundG : k + 2 ≤ G.card := by simpa [G] using hground
  have hCcard : C.card = k - 1 := card_initialSegment_of_le (by omega)
  have hIcard : I.card = k := card_initialSegment_of_le (by omega)
  have hUcard : U.card = k + 1 := card_initialSegment_of_le (by omega)
  have hInter : I ∩ M = C := initialSegment_inter_secondInitialSegment G k
  have hUnion : I ∪ M = U := initialSegment_union_secondInitialSegment G k
  have hMcard : M.card = k := by
    have h := Finset.card_union_add_card_inter I M
    rw [hUnion, hInter, hUcard, hCcard, hIcard] at h
    omega
  have hCI : C ⊆ I := initialSegment_mono G (by omega)
  have hIU : I ⊆ U := initialSegment_mono G (by omega)
  have hCU : C ⊆ U := hCI.trans hIU
  have hCM : C ⊆ M := by
    intro z hz
    have : z ∈ I ∩ M := hInter.symm ▸ hz
    exact (Finset.mem_inter.mp this).2
  have hMU : M ⊆ U := by
    intro z hz
    exact hUnion ▸ Finset.mem_union_right I hz
  have hIM : I ≠ M := by
    intro h
    have hcard := congrArg Finset.card hInter
    rw [h, Finset.inter_self, hMcard, hCcard] at hcard
    omega
  have hshape : ∀ X ∈ F, C ⊆ X ∨ X ⊆ U := by
    intro X hXF
    apply mem_yFamily_has_arm_shape
    exact hclass ▸ hXF
  obtain ⟨hIY, hMY, hbadY, _hPne, _hQne, _hPQ, _harms, _hadj⟩ :=
    yFamily_isCliqueSum (G := G) (k := k) (r := r) (s := s) hrG hrU hsC
  have hIF : I ∈ F := hclass.symm ▸ hIY
  have hMF : M ∈ F := hclass.symm ▸ hMY
  let iV : ExchangeV F := ⟨I, hIF⟩
  let mV : ExchangeV F := ⟨M, hMF⟩
  have hbad : IsCliqueSum F iV mV := by
    apply directCliqueSum_transport hclass hIF hMF hIY hMY
    simpa only [I, M, G] using hbadY
  have hAabove : A.val ∈ layerAbove F e := Finset.mem_filter.mpr ⟨A.prop, heA⟩
  have hBbelow : B.val ∈ layerBelow F e := Finset.mem_filter.mpr ⟨B.prop, heB⟩
  have heG : e ∈ G := mem_usedGround_direct A.prop heA
  have emit {Y X : Finset α}
      (hY : Y ∈ layerAbove F e) (hX : X ∈ layerBelow F e)
      (hYa : (layerAbove F e).card = 1 ∨
        Y ∉ directBarred (layerAbove F e) A.val)
      (hXa : (layerBelow F e).card = 1 ∨
        X ∉ directBarred (layerBelow F e) B.val)
      (hAdj : (exchangeGraph F).Adj
        ⟨Y, (Finset.mem_filter.mp hY).1⟩ ⟨X, (Finset.mem_filter.mp hX).1⟩) :
      HasAllowedCrossing F A.val B.val e := by
    obtain ⟨ξ, hξe, hξY, hform⟩ := replacement_of_adj_between_layers hF hY hX hAdj
    exact ⟨Y, X, ξ, hY, hX, hξe, hξY, hform, hYa, hXa⟩
  have completeAbove_of_middle (heC : e ∉ C) (heU : e ∈ U) :
      ∀ P Q : ExchangeV (layerAbove F e), P ≠ Q →
        (exchangeGraph (layerAbove F e)).Adj P Q := by
    have allUpper : ∀ X ∈ layerAbove F e, X ⊆ U := by
      intro X hX
      have hXF := (Finset.mem_filter.mp hX).1
      have heX := (Finset.mem_filter.mp hX).2
      rcases hshape X hXF with hCX | hXU
      · have hsub : insert e C ⊆ X := Finset.insert_subset heX hCX
        have heNotC : e ∉ C := heC
        have hcardIns : (insert e C).card = k := by
          rw [Finset.card_insert_of_notMem heNotC, hCcard]
          omega
        have hEq : X = insert e C := by
          symm
          exact Finset.eq_of_subset_of_card_le hsub (by rw [hF.2.1 X hXF, hcardIns])
        rw [hEq]
        exact Finset.insert_subset heU hCU
      · exact hXU
    intro P Q hPQ
    have hPQv : P.val ≠ Q.val := fun h => hPQ (Subtype.ext h)
    have hAdjF := direct_adj_of_common_upper hF hUcard
      (allUpper P.val P.prop) (allUpper Q.val Q.prop)
      (Finset.mem_filter.mp P.prop).1 (Finset.mem_filter.mp Q.prop).1 hPQv
    change P ≠ Q ∧ ((P.val ∆ Q.val).card = 2 ∨ (Q.val ∆ P.val).card = 2)
    exact ⟨hPQ, hAdjF.2⟩
  have completeBelow_of_middle (heC : e ∉ C) (heU : e ∈ U) :
      ∀ P Q : ExchangeV (layerBelow F e), P ≠ Q →
        (exchangeGraph (layerBelow F e)).Adj P Q := by
    have allCore : ∀ X ∈ layerBelow F e, C ⊆ X := by
      intro X hX
      have hXF := (Finset.mem_filter.mp hX).1
      have heX := (Finset.mem_filter.mp hX).2
      rcases hshape X hXF with hCX | hXU
      · exact hCX
      · have hsub : X ⊆ U.erase e := by
          intro z hz
          exact Finset.mem_erase.mpr ⟨fun hze => heX (hze ▸ hz), hXU hz⟩
        have hcardErase : (U.erase e).card = k := by
          rw [Finset.card_erase_of_mem heU, hUcard]
          omega
        have hEq : X = U.erase e :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hF.2.1 X hXF, hcardErase])
        rw [hEq]
        intro z hz
        exact Finset.mem_erase.mpr ⟨fun hze => heC (hze ▸ hz), hCU hz⟩
    intro P Q hPQ
    have hPQv : P.val ≠ Q.val := fun h => hPQ (Subtype.ext h)
    have hAdjF := direct_adj_of_common_core hF (by omega) hCcard
      (allCore P.val P.prop) (allCore Q.val Q.prop)
      (Finset.mem_filter.mp P.prop).1 (Finset.mem_filter.mp Q.prop).1 hPQv
    change P ≠ Q ∧ ((P.val ∆ Q.val).card = 2 ∨ (Q.val ∆ P.val).card = 2)
    exact ⟨hPQ, hAdjF.2⟩
  by_cases heC : e ∈ C
  · have hIabove : I ∈ layerAbove F e := Finset.mem_filter.mpr ⟨hIF, hCI heC⟩
    have hMabove : M ∈ layerAbove F e := Finset.mem_filter.mpr ⟨hMF, hCM heC⟩
    have hBelowUnique : ∀ X ∈ layerBelow F e, X = U.erase e := by
      intro X hX
      have hXF := (Finset.mem_filter.mp hX).1
      have heX := (Finset.mem_filter.mp hX).2
      rcases hshape X hXF with hCX | hXU
      · exact (heX (hCX heC)).elim
      · apply Finset.eq_of_subset_of_card_le
        · intro z hz
          exact Finset.mem_erase.mpr ⟨fun hze => heX (hze ▸ hz), hXU hz⟩
        · rw [hF.2.1 X hXF, Finset.card_erase_of_mem (hCU heC), hUcard]
          omega
    have hBform : B.val = U.erase e := hBelowUnique B.val hBbelow
    have hBelowOne : (layerBelow F e).card = 1 := by
      have hEq : layerBelow F e = {B.val} := by
        ext X
        constructor
        · intro hX
          have := (hBelowUnique X hX).trans hBform.symm
          simpa [this]
        · intro hX
          have : X = B.val := by simpa using hX
          exact this ▸ hBbelow
      rw [hEq]
      simp
    have hBU : B.val ⊆ U := hBform ▸ Finset.erase_subset e U
    by_cases hIa : I ∉ directBarred (layerAbove F e) A.val
    · have hAdj := direct_adj_of_common_upper hF hUcard hIU hBU hIF B.prop (by
        intro hEq
        exact heB (hEq ▸ hCI heC))
      exact emit hIabove hBbelow (Or.inr hIa) (Or.inl hBelowOne) hAdj
    by_cases hMa : M ∉ directBarred (layerAbove F e) A.val
    · have hAdj := direct_adj_of_common_upper hF hUcard hMU hBU hMF B.prop (by
        intro hEq
        exact heB (hEq ▸ hCM heC))
      exact emit hMabove hBbelow (Or.inr hMa) (Or.inl hBelowOne) hAdj
    · have hIbar : I ∈ directBarred (layerAbove F e) A.val := by simpa using hIa
      have hMbar : M ∈ directBarred (layerAbove F e) A.val := by simpa using hMa
      have hbadAbove : IsCliqueSum (layerAbove F e)
          ⟨I, hIabove⟩ ⟨M, hMabove⟩ := by
        rcases (mem_directBarred_iff.mp hIbar).2 with hIA | ⟨hA', hI', hAI⟩
        · rcases (mem_directBarred_iff.mp hMbar).2 with hMA | ⟨hA'', hM', hAM⟩
          · exact (hIM (hIA.trans hMA.symm)).elim
          · have hAeq : A.val = I := hIA.symm
            simpa [hAeq] using hAM
        · rcases (mem_directBarred_iff.mp hMbar).2 with hMA | ⟨hA'', hM', hAM⟩
          · have hAeq : A.val = M := hMA.symm
            have hswap := directCliqueSum_swap hAI
            simpa [hAeq] using hswap
          · have hEq := directCliqueSum_second_unique hAI hAM
            exact (hIM (congrArg Subtype.val hEq)).elim
      have hPairSub : ({I, M} : Finset (Finset α)) ⊆
          directBarred (layerAbove F e) A.val := by
        intro X hX
        rcases Finset.mem_insert.mp hX with rfl | hX
        · exact hIbar
        · have : X = M := by simpa using hX
          exact this ▸ hMbar
      have hBarEq : directBarred (layerAbove F e) A.val = {I, M} := by
        symm
        apply Finset.eq_of_subset_of_card_le hPairSub
        have hle := directBarred_card_le_two hAabove
        simpa [hIM] using hle
      rcases hbadAbove with ⟨_hIM', _hIu, _hMu, side,
        ⟨R, hRI, hRM, hRt⟩, ⟨S, hSI, hSM, hSf⟩, hside⟩
      have hRS : R ≠ S := by
        intro h
        exact Bool.noConfusion (hRt.symm.trans ((congrArg side h).trans hSf))
      have hnAdjRS : ¬(exchangeGraph (layerAbove F e)).Adj R S := by
        intro hAdj
        have hsides := (hside R S hRI hRM hSI hSM hRS).mp hAdj
        exact Bool.noConfusion (hRt.symm.trans (hsides.trans hSf))
      have chooseInner : ∃ Z : ExchangeV (layerAbove F e),
          Z ≠ ⟨I, hIabove⟩ ∧ Z ≠ ⟨M, hMabove⟩ ∧ Z.val ⊆ U := by
        rcases hshape R.val (Finset.mem_filter.mp R.prop).1 with hRC | hRU
        · rcases hshape S.val (Finset.mem_filter.mp S.prop).1 with hSC | hSU
          · have hAdjF := direct_adj_of_common_core hF (by omega) hCcard hRC hSC
              (Finset.mem_filter.mp R.prop).1 (Finset.mem_filter.mp S.prop).1
              (fun h => hRS (Subtype.ext h))
            have hAdjL : (exchangeGraph (layerAbove F e)).Adj R S := by
              change R ≠ S ∧ ((R.val ∆ S.val).card = 2 ∨ (S.val ∆ R.val).card = 2)
              exact ⟨hRS, hAdjF.2⟩
            exact (hnAdjRS hAdjL).elim
          · exact ⟨S, hSI, hSM, hSU⟩
        · exact ⟨R, hRI, hRM, hRU⟩
      obtain ⟨Z, hZI, hZM, hZU⟩ := chooseInner
      have hZout : Z.val ∉ directBarred (layerAbove F e) A.val := by
        rw [hBarEq]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        intro h
        rcases h with h | h
        · exact hZI (Subtype.ext h)
        · exact hZM (Subtype.ext h)
      have hAdj := direct_adj_of_common_upper hF hUcard hZU hBU
        (Finset.mem_filter.mp Z.prop).1 B.prop (by
          intro hEq
          exact heB (hEq ▸ (Finset.mem_filter.mp Z.prop).2))
      exact emit Z.prop hBbelow (Or.inr hZout) (Or.inl hBelowOne) hAdj
  · by_cases heU : e ∈ U
    · have hAboveComplete := completeAbove_of_middle heC heU
      have hBelowComplete := completeBelow_of_middle heC heU
      by_cases heI : e ∈ I
      · have heM : e ∉ M := by
          intro heM
          exact heC (hInter ▸ Finset.mem_inter.mpr ⟨heI, heM⟩)
        have hIabove : I ∈ layerAbove F e := Finset.mem_filter.mpr ⟨hIF, heI⟩
        have hMbelow : M ∈ layerBelow F e := Finset.mem_filter.mpr ⟨hMF, heM⟩
        by_cases hAI : A.val = I
        · have hBM : B.val ≠ M := by
            intro hBM
            apply hnotexc
            convert hbad using 1 <;> apply Subtype.ext
            · exact hAI
            · exact hBM
          obtain ⟨Y, hY, hYa⟩ := exists_directAllowed hAabove
          have hMout : M ∉ directBarred (layerBelow F e) B.val := by
            intro hbar
            rcases (mem_directBarred_iff.mp hbar).2 with h | ⟨hB', hM', hcs⟩
            · exact hBM h.symm
            · exact not_cliqueSum_of_complete hBelowComplete hcs
          have hAdj := (hbad.2.2.1 ⟨Y, (Finset.mem_filter.mp hY).1⟩ (by
            intro hEq
            have hv : Y = M := by
              simpa [mV] using congrArg Subtype.val hEq
            apply heM
            exact hv ▸ (Finset.mem_filter.mp hY).2)).symm
          exact emit hY hMbelow hYa (Or.inr hMout) hAdj
        · have hIout : I ∉ directBarred (layerAbove F e) A.val := by
            intro hbar
            rcases (mem_directBarred_iff.mp hbar).2 with h | ⟨hA', hI', hcs⟩
            · exact hAI h.symm
            · exact not_cliqueSum_of_complete hAboveComplete hcs
          obtain ⟨X, hX, hXa⟩ := exists_directAllowed hBbelow
          have hAdj := hbad.2.1 ⟨X, (Finset.mem_filter.mp hX).1⟩ (by
            intro hEq
            have hv : X = I := by
              simpa [iV] using congrArg Subtype.val hEq
            apply (Finset.mem_filter.mp hX).2
            exact hv.symm ▸ heI)
          exact emit hIabove hX (Or.inr hIout) hXa hAdj
      · have heM : e ∈ M := by
          have : e ∈ I ∪ M := hUnion.symm ▸ heU
          exact (Finset.mem_union.mp this).resolve_left heI
        have hMabove : M ∈ layerAbove F e := Finset.mem_filter.mpr ⟨hMF, heM⟩
        have hIbelow : I ∈ layerBelow F e := Finset.mem_filter.mpr ⟨hIF, heI⟩
        by_cases hAM : A.val = M
        · have hBI : B.val ≠ I := by
            intro hBI
            apply hnotexc
            have hswap := directCliqueSum_swap hbad
            convert hswap using 1 <;> apply Subtype.ext
            · exact hAM
            · exact hBI
          obtain ⟨Y, hY, hYa⟩ := exists_directAllowed hAabove
          have hIout : I ∉ directBarred (layerBelow F e) B.val := by
            intro hbar
            rcases (mem_directBarred_iff.mp hbar).2 with h | ⟨hB', hI', hcs⟩
            · exact hBI h.symm
            · exact not_cliqueSum_of_complete hBelowComplete hcs
          have hAdj := (hbad.2.1 ⟨Y, (Finset.mem_filter.mp hY).1⟩ (by
            intro hEq
            have hv : Y = I := by
              simpa [iV] using congrArg Subtype.val hEq
            apply heI
            exact hv ▸ (Finset.mem_filter.mp hY).2)).symm
          exact emit hY hIbelow hYa (Or.inr hIout) hAdj
        · have hMout : M ∉ directBarred (layerAbove F e) A.val := by
            intro hbar
            rcases (mem_directBarred_iff.mp hbar).2 with h | ⟨hA', hM', hcs⟩
            · exact hAM h.symm
            · exact not_cliqueSum_of_complete hAboveComplete hcs
          obtain ⟨X, hX, hXa⟩ := exists_directAllowed hBbelow
          have hAdj := hbad.2.2.1 ⟨X, (Finset.mem_filter.mp hX).1⟩ (by
            intro hEq
            have hv : X = M := by
              simpa [mV] using congrArg Subtype.val hEq
            apply (Finset.mem_filter.mp hX).2
            exact hv.symm ▸ heM)
          exact emit hMabove hX (Or.inr hMout) hXa hAdj
    · have hAboveUnique : ∀ X ∈ layerAbove F e, X = insert e C := by
        intro X hX
        have hXF := (Finset.mem_filter.mp hX).1
        have heX := (Finset.mem_filter.mp hX).2
        rcases hshape X hXF with hCX | hXU
        · symm
          apply Finset.eq_of_subset_of_card_le (Finset.insert_subset heX hCX)
          rw [Finset.card_insert_of_notMem (fun heC => heU (hCU heC)),
            hCcard, hF.2.1 X hXF]
          omega
        · exact (heU (hXU heX)).elim
      have hAform : A.val = insert e C := hAboveUnique A.val hAabove
      have hAboveOne : (layerAbove F e).card = 1 := by
        have hEq : layerAbove F e = {A.val} := by
          ext X
          constructor
          · intro hX
            have := (hAboveUnique X hX).trans hAform.symm
            simpa [this]
          · intro hX
            have : X = A.val := by simpa using hX
            exact this ▸ hAabove
        rw [hEq]
        simp
      have hAC : C ⊆ A.val := hAform ▸ Finset.subset_insert e C
      have hIbelow : I ∈ layerBelow F e :=
        Finset.mem_filter.mpr ⟨hIF, fun heI => heU (hIU heI)⟩
      have hMbelow : M ∈ layerBelow F e :=
        Finset.mem_filter.mpr ⟨hMF, fun heM => heU (hMU heM)⟩
      by_cases hIb : I ∉ directBarred (layerBelow F e) B.val
      · have hAdj := direct_adj_of_common_core hF (by omega) hCcard hAC hCI
          A.prop hIF (by intro hEq; exact (fun he => heU (hIU he)) (hEq ▸ heA))
        exact emit hAabove hIbelow (Or.inl hAboveOne) (Or.inr hIb) hAdj
      by_cases hMb : M ∉ directBarred (layerBelow F e) B.val
      · have hAdj := direct_adj_of_common_core hF (by omega) hCcard hAC hCM
          A.prop hMF (by intro hEq; exact (fun he => heU (hMU he)) (hEq ▸ heA))
        exact emit hAabove hMbelow (Or.inl hAboveOne) (Or.inr hMb) hAdj
      · have hIbar : I ∈ directBarred (layerBelow F e) B.val := by simpa using hIb
        have hMbar : M ∈ directBarred (layerBelow F e) B.val := by simpa using hMb
        have hbadBelow : IsCliqueSum (layerBelow F e)
            ⟨I, hIbelow⟩ ⟨M, hMbelow⟩ := by
          rcases (mem_directBarred_iff.mp hIbar).2 with hIB | ⟨hB', hI', hBI⟩
          · rcases (mem_directBarred_iff.mp hMbar).2 with hMB | ⟨hB'', hM', hBM⟩
            · exact (hIM (hIB.trans hMB.symm)).elim
            · have hBeq : B.val = I := hIB.symm
              simpa [hBeq] using hBM
          · rcases (mem_directBarred_iff.mp hMbar).2 with hMB | ⟨hB'', hM', hBM⟩
            · have hBeq : B.val = M := hMB.symm
              have hswap := directCliqueSum_swap hBI
              simpa [hBeq] using hswap
            · have hEq := directCliqueSum_second_unique hBI hBM
              exact (hIM (congrArg Subtype.val hEq)).elim
        have hPairSub : ({I, M} : Finset (Finset α)) ⊆
            directBarred (layerBelow F e) B.val := by
          intro X hX
          rcases Finset.mem_insert.mp hX with rfl | hX
          · exact hIbar
          · have : X = M := by simpa using hX
            exact this ▸ hMbar
        have hBarEq : directBarred (layerBelow F e) B.val = {I, M} := by
          symm
          apply Finset.eq_of_subset_of_card_le hPairSub
          have hle := directBarred_card_le_two hBbelow
          simpa [hIM] using hle
        rcases hbadBelow with ⟨_hIM', _hIu, _hMu, side,
          ⟨R, hRI, hRM, hRt⟩, ⟨S, hSI, hSM, hSf⟩, hside⟩
        have hRS : R ≠ S := by
          intro h
          exact Bool.noConfusion (hRt.symm.trans ((congrArg side h).trans hSf))
        have hnAdjRS : ¬(exchangeGraph (layerBelow F e)).Adj R S := by
          intro hAdj
          have hsides := (hside R S hRI hRM hSI hSM hRS).mp hAdj
          exact Bool.noConfusion (hRt.symm.trans (hsides.trans hSf))
        have chooseOuter : ∃ Z : ExchangeV (layerBelow F e),
            Z ≠ ⟨I, hIbelow⟩ ∧ Z ≠ ⟨M, hMbelow⟩ ∧ C ⊆ Z.val := by
          rcases hshape R.val (Finset.mem_filter.mp R.prop).1 with hRC | hRU
          · exact ⟨R, hRI, hRM, hRC⟩
          · rcases hshape S.val (Finset.mem_filter.mp S.prop).1 with hSC | hSU
            · exact ⟨S, hSI, hSM, hSC⟩
            · have hAdjF := direct_adj_of_common_upper hF hUcard hRU hSU
                (Finset.mem_filter.mp R.prop).1 (Finset.mem_filter.mp S.prop).1
                (fun h => hRS (Subtype.ext h))
              have hAdjL : (exchangeGraph (layerBelow F e)).Adj R S := by
                change R ≠ S ∧ ((R.val ∆ S.val).card = 2 ∨ (S.val ∆ R.val).card = 2)
                exact ⟨hRS, hAdjF.2⟩
              exact (hnAdjRS hAdjL).elim
        obtain ⟨Z, hZI, hZM, hZC⟩ := chooseOuter
        have hZout : Z.val ∉ directBarred (layerBelow F e) B.val := by
          rw [hBarEq]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          intro h
          rcases h with h | h
          · exact hZI (Subtype.ext h)
          · exact hZM (Subtype.ext h)
        have hAdj := direct_adj_of_common_core hF (by omega) hCcard hAC hZC
          A.prop (Finset.mem_filter.mp Z.prop).1 (by
            intro hEq
            exact (Finset.mem_filter.mp Z.prop).2 (hEq ▸ heA))
        exact emit hAabove Z.prop (Or.inl hAboveOne) (Or.inr hZout) hAdj

set_option maxHeartbeats 2000000 in
-- The four explicit near-coordinate cases elaborate a large collection of Finset equalities.
private theorem direct_XJ_crossing
    {F : Finset (Finset α)} {k : ℕ} (hF : IsShifted F k)
    {A B : ExchangeV F} {e : α} (heA : e ∈ A.val) (heB : e ∉ B.val)
    (hk : 2 ≤ k) (hground : k + 2 ≤ (usedGround F).card)
    (hXJ : directXJ (usedGround F) k ∈ F) :
    HasAllowedCrossing F A.val B.val e := by
  classical
  let G := usedGround F
  let C := initialSegment G (k - 2)
  let U := initialSegment G (k + 2)
  have hgroundG : k + 2 ≤ G.card := by simpa [G] using hground
  have hCcard : C.card = k - 2 := card_initialSegment_of_le (by
    simpa [G] using (show k - 2 ≤ (usedGround F).card by omega))
  have hUcard : U.card = k + 2 := card_initialSegment_of_le (by
    simpa [G] using hground)
  have heG : e ∈ G := mem_usedGround_direct A.prop heA
  have hAabove : A.val ∈ layerAbove F e := Finset.mem_filter.mpr ⟨A.prop, heA⟩
  have hBbelow : B.val ∈ layerBelow F e := Finset.mem_filter.mpr ⟨B.prop, heB⟩
  have emit {Y X : Finset α}
      (hY : Y ∈ layerAbove F e) (hX : X ∈ layerBelow F e)
      (hYa : (layerAbove F e).card = 1 ∨
        Y ∉ directBarred (layerAbove F e) A.val)
      (hXa : (layerBelow F e).card = 1 ∨
        X ∉ directBarred (layerBelow F e) B.val)
      (hAdj : (exchangeGraph F).Adj
        ⟨Y, (Finset.mem_filter.mp hY).1⟩ ⟨X, (Finset.mem_filter.mp hX).1⟩) :
      HasAllowedCrossing F A.val B.val e := by
    obtain ⟨ξ, hξe, hξY, hform⟩ := replacement_of_adj_between_layers hF hY hX hAdj
    exact ⟨Y, X, ξ, hY, hX, hξe, hξY, hform, hYa, hXa⟩
  by_cases heC : e ∈ C
  · /- Far below the middle: an allowed avoiding member has at least three
       distinct upward sources, while at most two of them are barred. -/
    obtain ⟨Z, hZbelow, hZa⟩ := exists_directAllowed hBbelow
    have hZF : Z ∈ F := (Finset.mem_filter.mp hZbelow).1
    have heZ : e ∉ Z := (Finset.mem_filter.mp hZbelow).2
    let T := Z.filter fun z => e < z
    have hlowSub : (Z.filter fun z => ¬ e < z) ⊆ C.erase e := by
      intro z hz
      have hzZ := (Finset.mem_filter.mp hz).1
      have hze : z ≤ e := le_of_not_gt (Finset.mem_filter.mp hz).2
      have hzne : z ≠ e := fun h => heZ (h ▸ hzZ)
      have hze' : z < e := lt_of_le_of_ne hze hzne
      exact Finset.mem_erase.mpr ⟨hzne, initialSegment_ambient_lowerClosed hF e heC z hze'⟩
    have hlowCard : (Z.filter fun z => ¬ e < z).card ≤ k - 3 := by
      have hle := Finset.card_le_card hlowSub
      have harith : k - 2 - 1 = k - 3 := by omega
      rw [Finset.card_erase_of_mem heC, hCcard, harith] at hle
      omega
    have hTcard : 3 ≤ T.card := by
      have hCpos : 0 < C.card := Finset.card_pos.mpr ⟨e, heC⟩
      have hpart := Finset.card_filter_add_card_filter_not
        (s := Z) (p := fun z => e < z)
      have hZcard := hF.2.1 Z hZF
      change T.card + (Z.filter fun z => ¬ e < z).card = Z.card at hpart
      omega
    let sources : Finset (Finset α) := T.image fun z => insert e (Z.erase z)
    have hsource_inj : Set.InjOn (fun z => insert e (Z.erase z)) T := by
      intro x hx y hy hEq
      have hxZ : x ∈ Z := (Finset.mem_filter.mp hx).1
      have hyZ : y ∈ Z := (Finset.mem_filter.mp hy).1
      have hErase : Z.erase x = Z.erase y := by
        have := congrArg (fun S : Finset α => S.erase e) hEq
        simpa [heZ, (Finset.mem_filter.mp hx).2.ne',
          (Finset.mem_filter.mp hy).2.ne'] using this
      exact (Finset.erase_inj Z hxZ).mp hErase
    have hsourcesCard : sources.card = T.card := by
      exact Finset.card_image_of_injOn hsource_inj
    have hsourcesThree : 3 ≤ sources.card := by omega
    have hsourcesSub : sources ⊆ layerAbove F e := by
      intro W hW
      obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hW
      have hzZ : z ∈ Z := (Finset.mem_filter.mp hzT).1
      have hez : e < z := (Finset.mem_filter.mp hzT).2
      have hWF : insert e (Z.erase z) ∈ F :=
        hF.2.2 Z hZF e z hzZ hez heZ
      exact Finset.mem_filter.mpr ⟨hWF, Finset.mem_insert_self _ _⟩
    have hnsub : ¬ sources ⊆ directBarred (layerAbove F e) A.val := by
      intro hsub
      have hle := Finset.card_le_card hsub
      have hbar := directBarred_card_le_two hAabove
      omega
    obtain ⟨W, hWs, hWout⟩ := Finset.not_subset.mp hnsub
    have hWabove := hsourcesSub hWs
    obtain ⟨z, hzT, hWform⟩ := Finset.mem_image.mp hWs
    have hzZ : z ∈ Z := (Finset.mem_filter.mp hzT).1
    have hez : e < z := (Finset.mem_filter.mp hzT).2
    have hAdjZW := exchangeGraph_adj_of_replacement hZF
      (Finset.mem_filter.mp hWabove).1 hzZ heZ hez.ne hWform.symm
    exact emit hWabove hZbelow (Or.inr hWout) hZa hAdjZW.symm
  · by_cases heU : e ∈ U
    · /- The four near positions are handled by the five-vertex path in the
         six-set hexagon. -/
      obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hbc, hcd⟩ :=
        direct_coordinate_data G hk (by simpa [G] using hground)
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
      have hK : initialSegment G k = insert b (insert a C) := by
        rw [step k, hKpred, hb]
        ext x
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
        simp [or_assoc, or_left_comm, or_comm]
      have hKsucc : initialSegment G (k + 1) =
          insert c (insert b (insert a C)) := by
        rw [step (k + 1), show k + 1 - 1 = k by omega, hK, hc]
        ext x
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
        simp [or_assoc, or_left_comm, or_comm]
      have hUform : U = insert d (insert c (insert b (insert a C))) := by
        rw [show U = initialSegment G (k + 2) from rfl, step (k + 2),
          show k + 2 - 1 = k + 1 by omega, hKsucc, hd]
        ext x
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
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
      have hba : b ≠ a := hab.ne'
      have hca : c ≠ a := (hab.trans hbc).ne'
      have hcb : c ≠ b := hbc.ne'
      have hda : d ≠ a := (hab.trans (hbc.trans hcd)).ne'
      have hdb : d ≠ b := (hbc.trans hcd).ne'
      have hdc : d ≠ c := hcd.ne'
      let ab := insert a (insert b C)
      let ac := insert a (insert c C)
      let ad := insert a (insert d C)
      let bc := insert b (insert c C)
      let bd := insert b (insert d C)
      let cd := insert c (insert d C)
      have hIform : initialSegment G k = ab := by
        simp only [ab]
        rw [hK, Finset.insert_comm b a]
      have hMform : secondInitialSegment G k = ac := by
        rw [secondInitialSegment]
        have hpos : initialSegment G (k + 1) \ initialSegment G k = {c} := by
          rw [← hc, groundPosition, show k + 1 - 1 = k by omega]
        rw [hKpred, hpos]
        simp [ac, Finset.union_comm]
      have hXPform : directXP G k = ad := by
        rw [directXP, hKpred, hd]
        simp [ad, Finset.union_comm]
      have hXQform : directXQ G k = bc := by
        rw [directXQ, initialSegment_succ_sdiff_position_pred G hk, hb, hc]
        simp [bc, C, Finset.union_comm, Finset.union_left_comm]
      have hXJform : directXJ G k = bd := by
        rw [directXJ, hb, hd]
        simp [bd, C, Finset.union_comm, Finset.union_left_comm]
      have hXP : ad ∈ F := by
        have hmem : directXP G k ∈ F := direct_mem_XP_of_far hF hk hground hXJ
          (by rw [hXJform]; simp [bd, hdb, hdC]) hdKsucc
        rwa [hXPform] at hmem
      have hXQ : bc ∈ F := by
        have haKpred : a ∈ initialSegment G (k - 1) := by
          rw [hKpred]
          simp
        have hmem : directXQ G k ∈ F := direct_mem_XQ_of_missing hF hk hground hXJ
          haKpred (by rw [hXJform]; simp [bd, hab.ne, (hab.trans (hbc.trans hcd)).ne, haC])
        rwa [hXQform] at hmem
      have hBD : bd ∈ F := hXJform ▸ hXJ
      have hAD : ad ≠ bd := by
        intro h
        have haAD : a ∈ ad := by simp [ad]
        have haBD : a ∉ bd := by
          simp [bd, hab.ne, (hab.trans (hbc.trans hcd)).ne, haC]
        exact haBD (h ▸ haAD)
      have htwo : 2 ≤ F.card := by
        have hsub : ({ad, bd} : Finset (Finset α)) ⊆ F := by
          intro X hX
          simp only [Finset.mem_insert, Finset.mem_singleton] at hX
          rcases hX with rfl | rfl
          · exact hXP
          · exact hBD
        have := Finset.card_le_card hsub
        simpa [hAD] using this
      obtain ⟨m₁, m₂, hm₁, hm₂, _h2, _h3⟩ := lemma1_bottom hF htwo
      have hm₁coord := galeLeast_eq_initialSegment hF hm₁
      have hm₂coord := galeSecondLeast_eq_secondInitialSegment hF htwo hm₁ hm₂
      have hAB : ab ∈ F := by
        rw [← hIform, ← hm₁coord]
        exact hm₁.1
      have hAC : ac ∈ F := by
        rw [← hMform, ← hm₂coord]
        exact hm₂.1
      have adjPair (x y z : α)
          (hxC : x ∉ C) (hyC : y ∉ C) (hzC : z ∉ C)
          (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
          (hXF : insert x (insert z C) ∈ F)
          (hYF : insert y (insert z C) ∈ F) :
          (exchangeGraph F).Adj
            ⟨insert x (insert z C), hXF⟩ ⟨insert y (insert z C), hYF⟩ := by
        apply exchangeGraph_adj_of_replacement hXF hYF
            (j := x) (i := y)
        · simp
        · simp [hxy.symm, hyz, hyC]
        · exact hxy.symm
        · have hxbase : x ∉ insert z C := by simp [hxz, hxC]
          rw [Finset.erase_insert hxbase]
      have hc_le_of_notMem {x : α} (hxG : x ∈ G)
          (hx : x ∉ initialSegment G k) : c ≤ x := by
        let ic : Fin G.card := ⟨k, by omega⟩
        have hcEnum : c = G.orderEmbOfFin rfl ic := by
          have hicmem : G.orderEmbOfFin rfl ic ∈ groundPosition G (k + 1) := by
            rw [groundPosition]
            simp only [Finset.mem_sdiff]
            constructor
            · rw [initialSegment_orderEmbOfFin_mem_iff]
              change k < k + 1
              omega
            · rw [initialSegment_orderEmbOfFin_mem_iff]
              change ¬k < k + 1 - 1
              omega
          have : G.orderEmbOfFin rfl ic = c := by simpa [hc] using hicmem
          exact this.symm
        exact direct_point_le_of_notMem_initial G (by omega) c hcEnum hxG hx
      have hd_le_of_notMem {x : α} (hxG : x ∈ G)
          (hx : x ∉ initialSegment G (k + 1)) : d ≤ x := by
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
              change ¬k + 1 < k + 2 - 1
              omega
          have : G.orderEmbOfFin rfl id = d := by simpa [hd] using hidmem
          exact this.symm
        exact direct_point_le_of_notMem_initial G (by omega) d hdEnum hxG hx
      have hepos : e = a ∨ e = b ∨ e = c ∨ e = d := by
        rw [hUform] at heU
        simp only [Finset.mem_insert] at heU
        rcases heU with h | h | h | h | h
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact (heC h).elim
      rcases hepos with hea | heb | hec | hed
      · subst e
        have haTop : a ∈ initialSegment G (k - 1) := by rw [hKpred]; simp
        have haK : a ∈ initialSegment G k := initialSegment_mono G (by omega) haTop
        have haKsucc : a ∈ initialSegment G (k + 1) :=
          initialSegment_mono G (by omega) haTop
        have hLinkFirst : insert a (initialSegment (G.erase a) (k - 1)) = ab := by
          rw [initialSegment_erase_eq_erase_succ_of_mem (by omega) haTop,
            show k - 1 + 1 = k by omega, Finset.insert_erase haK, hIform]
        have hLinkSecond : insert a (secondInitialSegment (G.erase a) (k - 1)) = ac := by
          rw [secondInitialSegment_erase_of_mem_initial (by omega) (by omega) haTop,
            show k - 1 + 2 = k + 1 by omega, hKpred, hc]
          ext x
          simp [ac, hca, haC]
        have hLowerFirst : initialSegment (G.erase a) k = bc := by
          rw [initialSegment_erase_eq_erase_succ_of_mem (by omega) haK,
            hKsucc]
          ext x
          simp only [bc, Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hxa, hxc | hxb | hxa' | hxC⟩
            · exact Or.inr (Or.inl hxc)
            · exact Or.inl hxb
            · exact (hxa hxa').elim
            · exact Or.inr (Or.inr hxC)
          · intro hx
            refine ⟨?_, ?_⟩
            · rintro rfl
              rcases hx with h | h | h
              · exact hab.ne h
              · exact (hab.trans hbc).ne h
              · exact haC h
            · rcases hx with h | h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inl h
              · exact Or.inr (Or.inr (Or.inr h))
        have hLowerSecond : secondInitialSegment (G.erase a) k = bd := by
          rw [secondInitialSegment_erase_of_mem_initial (by omega) (by omega) haK,
            hK, hd]
          ext x
          simp only [bd, Finset.mem_union, Finset.mem_singleton,
            Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (⟨hxa, hxb | hxa' | hxC⟩ | hxd)
            · exact Or.inl hxb
            · exact (hxa hxa').elim
            · exact Or.inr (Or.inr hxC)
            · exact Or.inr (Or.inl hxd)
          · intro hx
            rcases hx with hxb | hxd | hxC
            · exact Or.inl ⟨fun hxa => hab.ne (hxa.symm.trans hxb), Or.inl hxb⟩
            · exact Or.inr hxd
            · exact Or.inl ⟨fun hxa => haC (hxa ▸ hxC), Or.inr (Or.inr hxC)⟩
        have hADabove : ad ∈ layerAbove F a :=
          Finset.mem_filter.mpr ⟨hXP, by simp [ad]⟩
        have hABabove : ab ∈ layerAbove F a :=
          Finset.mem_filter.mpr ⟨hAB, by simp [ab]⟩
        have hACabove : ac ∈ layerAbove F a :=
          Finset.mem_filter.mpr ⟨hAC, by simp [ac]⟩
        have hBDbelow : bd ∈ layerBelow F a :=
          Finset.mem_filter.mpr ⟨hBD, by
            simp [bd, hab.ne, (hab.trans (hbc.trans hcd)).ne, haC]⟩
        have hBCbelow : bc ∈ layerBelow F a :=
          Finset.mem_filter.mpr ⟨hXQ, by
            simp [bc, hab.ne, (hab.trans hbc).ne, haC]⟩
        have hbarAbove : directBarred (layerAbove F a) A.val = {A.val} ∨
            directBarred (layerAbove F a) A.val = {ab, ac} := by
          apply directBarred_eq_endpoint_or_pair hAabove
          intro Y hY hbadY
          have hbot := direct_link_clique_pair_is_bottom hF hbadY
          rw [hLinkFirst, hLinkSecond] at hbot
          exact hbot
        have hbarBelow : directBarred (layerBelow F a) B.val = {B.val} ∨
            directBarred (layerBelow F a) B.val = {bd, bc} := by
          apply directBarred_eq_endpoint_or_pair hBbelow
          intro Y hY hbadY
          have hbot := direct_lower_clique_pair_is_bottom hF hbadY
          rw [hLowerFirst, hLowerSecond] at hbot
          simpa [Finset.pair_comm] using hbot
        have hADAB : ad ≠ ab := by
          intro h
          have hdAD : d ∈ ad := by simp [ad]
          have hdAB : d ∉ ab := by simp [ab, hda, hdb, hdC]
          exact hdAB (h ▸ hdAD)
        have hADAC : ad ≠ ac := by
          intro h
          have hdAD : d ∈ ad := by simp [ad]
          have hdAC : d ∉ ac := by simp [ac, hda, hdc, hdC]
          exact hdAC (h ▸ hdAD)
        have hABAC : ab ≠ ac := by
          intro h
          have hbAB : b ∈ ab := by simp [ab]
          have hbAC : b ∉ ac := by simp [ac, hba, hbc.ne, hbC]
          exact hbAC (h ▸ hbAB)
        have hBDBC : bd ≠ bc := by
          intro h
          have hdBD : d ∈ bd := by simp [bd]
          have hdBC : d ∉ bc := by simp [bc, hdb, hdc, hdC]
          exact hdBC (h ▸ hdBD)
        have hADBD : (exchangeGraph F).Adj ⟨ad, hXP⟩ ⟨bd, hBD⟩ := by
          simpa [ad, bd, Finset.insert_comm] using
            adjPair a b d haC hbC hdC hab.ne (hab.trans (hbc.trans hcd)).ne
              (hbc.trans hcd).ne hXP hBD
        have hABBD : (exchangeGraph F).Adj ⟨ab, hAB⟩ ⟨bd, hBD⟩ := by
          simpa [ab, bd, Finset.insert_comm] using
            adjPair a d b haC hdC hbC (hab.trans (hbc.trans hcd)).ne hab.ne
              (hbc.trans hcd).ne' hAB (by simpa [Finset.insert_comm] using hBD)
        have hABBC : (exchangeGraph F).Adj ⟨ab, hAB⟩ ⟨bc, hXQ⟩ := by
          simpa [ab, bc, Finset.insert_comm] using
            adjPair a c b haC hcC hbC (hab.trans hbc).ne hab.ne
              hbc.ne' hAB (by simpa [Finset.insert_comm] using hXQ)
        have hACBC : (exchangeGraph F).Adj ⟨ac, hAC⟩ ⟨bc, hXQ⟩ := by
          simpa [ac, bc, Finset.insert_comm] using
            adjPair a b c haC hbC hcC hab.ne (hab.trans hbc).ne
              hbc.ne hAC hXQ
        let R : Finset α → Finset α → Prop := fun Y X =>
          ∃ (hY : Y ∈ layerAbove F a) (hX : X ∈ layerBelow F a),
            (exchangeGraph F).Adj ⟨Y, (Finset.mem_filter.mp hY).1⟩
              ⟨X, (Finset.mem_filter.mp hX).1⟩
        have hR₁₁ : R ad bd := ⟨hADabove, hBDbelow, hADBD⟩
        have hR₂₁ : R ab bd := ⟨hABabove, hBDbelow, hABBD⟩
        have hR₂₂ : R ab bc := ⟨hABabove, hBCbelow, hABBC⟩
        have hR₃₂ : R ac bc := ⟨hACabove, hBCbelow, hACBC⟩
        have rescueN (hpair : directBarred (layerBelow F a) B.val = {bd, bc}) :
            ∃ X, X ∉ directBarred (layerBelow F a) B.val ∧ R ad X ∧ R ac X := by
          have hbadRaw := direct_cliqueSum_of_barred_pair hBbelow hBDbelow hBCbelow hBDBC hpair
          have hbadP := isCliqueSum_map_iso (directLowerGraphIso F a) hbadRaw
          obtain ⟨r, s, hrH, hrOut, hsH, hrow⟩ :=
            direct_layerBelow_cliqueSum_yFamily_row hF ⟨B.val, hBbelow⟩ hbadP
          let H := G.erase a
          have hSmall : initialSegment H (k - 1) = insert b C := by
            rw [show H = G.erase a from rfl,
              initialSegment_erase_eq_erase_succ_of_mem (by omega) haTop,
              show k - 1 + 1 = k by omega, hK]
            ext x
            simp only [Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨hxa, hxb | hxa' | hxC⟩
              · exact Or.inl hxb
              · exact (hxa hxa').elim
              · exact Or.inr hxC
            · intro hx
              refine ⟨?_, ?_⟩
              · rintro rfl
                rcases hx with h | h
                · exact hab.ne h
                · exact haC h
              · rcases hx with h | h
                · exact Or.inl h
                · exact Or.inr (Or.inr h)
          have hUpper : initialSegment H (k + 1) = insert d (insert c (insert b C)) := by
            rw [show H = G.erase a from rfl,
              initialSegment_erase_eq_erase_succ_of_mem (by omega) haKsucc,
              show k + 1 + 1 = k + 2 by omega]
            change (initialSegment G (k + 2)).erase a = _
            rw [← show U = initialSegment G (k + 2) from rfl, hUform]
            ext x
            simp only [Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨hxa, hxd | hxc | hxb | hxa' | hxC⟩
              · exact Or.inl hxd
              · exact Or.inr (Or.inl hxc)
              · exact Or.inr (Or.inr (Or.inl hxb))
              · exact (hxa hxa').elim
              · exact Or.inr (Or.inr (Or.inr hxC))
            · intro hx
              refine ⟨?_, ?_⟩
              · rintro rfl
                rcases hx with h | h | h | h
                · exact (hab.trans (hbc.trans hcd)).ne h
                · exact (hab.trans hbc).ne h
                · exact hab.ne h
                · exact haC h
              · rcases hx with h | h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          have hsb : s.val ≤ b := by
            have hs : s.val ∈ insert b C := hSmall ▸ hsH
            rcases Finset.mem_insert.mp hs with h | hsC
            · exact h ▸ le_rfl
            · have hsa : s.val ≤ a := by
                by_contra hnot
                have has : a < s.val := lt_of_not_ge hnot
                exact haC (initialSegment_ambient_lowerClosed hF s.val hsC a has)
              exact hsa.trans hab.le
          have hCDinner : cd ∈ yInnerArm H k s.val := by
            rw [yInnerArm]
            apply Finset.mem_image.mpr
            refine ⟨b, Finset.mem_filter.mpr ⟨hSmall.symm ▸ (by simp), hsb⟩, ?_⟩
            rw [hUpper]
            ext x
            simp only [cd, Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨hxb, hxd | hxc | hxb' | hxC⟩
              · exact Or.inr (Or.inl hxd)
              · exact Or.inl hxc
              · exact (hxb hxb').elim
              · exact Or.inr (Or.inr hxC)
            · intro hx
              refine ⟨?_, ?_⟩
              · rintro rfl
                rcases hx with h | h | h
                · exact hbc.ne h
                · exact (hbc.trans hcd).ne h
                · exact hbC h
              · rcases hx with h | h | h
                · exact Or.inr (Or.inl h)
                · exact Or.inl h
                · exact Or.inr (Or.inr (Or.inr h))
          have hCDbelow : cd ∈ layerBelow F a := by
            rw [hrow, yFamily]
            exact Finset.mem_union_right _ hCDinner
          have hCDout : cd ∉ directBarred (layerBelow F a) B.val := by
            rw [hpair]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h)
            ·
              have hcCD : c ∈ cd := by simp [cd]
              have hcBD : c ∉ bd := by simp [bd, hcb, hcd.ne, hcC]
              exact hcBD (h ▸ hcCD)
            ·
              have hdCD : d ∈ cd := by simp [cd]
              have hdBC : d ∉ bc := by simp [bc, hdb, hdc, hdC]
              exact hdBC (h ▸ hdCD)
          have hADCD : (exchangeGraph F).Adj ⟨ad, hXP⟩
              ⟨cd, (Finset.mem_filter.mp hCDbelow).1⟩ := by
            simpa [ad, cd, Finset.insert_comm] using
              adjPair a c d haC hcC hdC (hab.trans hbc).ne
                (hab.trans (hbc.trans hcd)).ne hcd.ne
                hXP (Finset.mem_filter.mp hCDbelow).1
          have hACCD : (exchangeGraph F).Adj ⟨ac, hAC⟩
              ⟨cd, (Finset.mem_filter.mp hCDbelow).1⟩ := by
            simpa [ac, cd, Finset.insert_comm] using
              adjPair a d c haC hdC hcC (hab.trans (hbc.trans hcd)).ne
                (hab.trans hbc).ne hcd.ne' hAC
                (by simpa [cd, Finset.insert_comm] using
                  (Finset.mem_filter.mp hCDbelow).1)
          exact ⟨cd, hCDout, ⟨hADabove, hCDbelow, hADCD⟩,
            ⟨hACabove, hCDbelow, hACCD⟩⟩
        have rescueW (hpairA : directBarred (layerAbove F a) A.val = {ab, ac})
            (hsingleB : directBarred (layerBelow F a) B.val = {B.val})
            (hv₁ : bd = B.val) :
            ∃ Y, Y ∉ directBarred (layerAbove F a) A.val ∧ R Y bc := by
          have hbadRaw := direct_cliqueSum_of_barred_pair hAabove hABabove hACabove hABAC hpairA
          have hbadP := isCliqueSum_map_iso (directLinkGraphIso F a) hbadRaw
          obtain ⟨r, s, hrH, hrOut, hsH, hrow⟩ :=
            direct_link_cliqueSum_yFamily_row hF ⟨A.val, hAabove⟩ hbadP
          let H := G.erase a
          let T := initialSegment H k
          let W := insert a (T.erase s.val)
          have hCoreH : initialSegment H (k - 2) = C := by
            rw [show H = G.erase a from rfl,
              initialSegment_erase_eq_self_of_notMem (by omega) haC]
          have hTopH : T = bc := by
            rw [show T = initialSegment (G.erase a) k from rfl,
              initialSegment_erase_eq_erase_succ_of_mem (by omega) haK, hKsucc]
            ext x
            simp only [bc, Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨hxa, hxc | hxb | hxa' | hxC⟩
              · exact Or.inr (Or.inl hxc)
              · exact Or.inl hxb
              · exact (hxa hxa').elim
              · exact Or.inr (Or.inr hxC)
            · intro hx
              refine ⟨?_, ?_⟩
              · rintro rfl
                rcases hx with h | h | h
                · exact hab.ne h
                · exact (hab.trans hbc).ne h
                · exact haC h
              · rcases hx with h | h | h
                · exact Or.inr (Or.inl h)
                · exact Or.inl h
                · exact Or.inr (Or.inr (Or.inr h))
          have hTinner : T.erase s.val ∈ yInnerArm H (k - 1) s.val := by
            rw [yInnerArm, show k - 1 + 1 = k by omega,
              show k - 1 - 1 = k - 2 by omega]
            exact Finset.mem_image.mpr ⟨s.val,
              Finset.mem_filter.mpr ⟨hsH, le_rfl⟩, rfl⟩
          have hWabove : W ∈ layerAbove F a := by
            rw [hrow]
            exact Finset.mem_image.mpr ⟨T.erase s.val,
              (by rw [yFamily]; exact Finset.mem_union_right _ hTinner), rfl⟩
          have hsC' : s.val ∈ C := hCoreH ▸ hsH
          have hsW : s.val ∉ W := by simp [W, s.property]
          have hWout : W ∉ directBarred (layerAbove F a) A.val := by
            rw [hpairA]
            have hsAB : s.val ∈ ab := by simp [ab, hsC']
            have hsAC : s.val ∈ ac := by simp [ac, hsC']
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact fun h => h.elim (fun hWAB => hsW (hWAB ▸ hsAB))
              (fun hWAC => hsW (hWAC ▸ hsAC))
          have htarget : bc = insert s.val (W.erase a) := by
            have haT : a ∉ T := by
              intro ha
              have haH := initialSegment_subset H k ha
              exact (Finset.mem_erase.mp haH).1 rfl
            have haNot : a ∉ T.erase s.val := by
              intro ha
              exact haT (Finset.mem_erase.mp ha).2
            rw [show W = insert a (T.erase s.val) from rfl,
              Finset.erase_insert haNot]
            have hsT : s.val ∈ T := by
              exact initialSegment_mono H (Nat.sub_le k 2) hsH
            rw [Finset.insert_erase hsT, hTopH]
          have hAdj := exchangeGraph_adj_of_replacement
            (Finset.mem_filter.mp hWabove).1 hXQ (j := a) (i := s.val)
            (by simp [W]) hsW s.property htarget
          exact ⟨W, hWout, ⟨hWabove, hBCbelow, hAdj⟩⟩
        obtain ⟨Y, X, hYout, hXout, hR⟩ := direct_five_path_selection
          (directBarred (layerAbove F a) A.val)
          (directBarred (layerBelow F a) B.val) A.val B.val
          ad ab ac bd bc R hADAB hADAC hABAC hBDBC hbarAbove hbarBelow
          hR₁₁ hR₂₁ hR₂₂ hR₃₂ rescueN rescueW
        rcases hR with ⟨hY, hX, hAdj⟩
        exact emit hY hX (Or.inr hYout) (Or.inr hXout) hAdj
      · subst e
        have hbTop : b ∈ initialSegment G k := by rw [hK]; simp
        have hbKsucc : b ∈ initialSegment G (k + 1) :=
          initialSegment_mono G (by omega) hbTop
        have hLinkFirst : insert b (initialSegment (G.erase b) (k - 1)) = ab := by
          rw [initialSegment_erase_eq_self_of_notMem (by omega) hbKpred, hKpred]
          ext x
          simp [ab, Finset.insert_comm]
        have hLinkSecond : insert b (secondInitialSegment (G.erase b) (k - 1)) = bc := by
          have hbTop' : b ∈ initialSegment G (k - 1 + 1) := by
            simpa [show k - 1 + 1 = k by omega] using hbTop
          rw [secondInitialSegment_erase_of_top_initial (by omega) (by omega) hbTop' hbKpred,
            show k - 1 - 1 = k - 2 by omega,
            show k - 1 + 2 = k + 1 by omega, hc]
          change insert b (C ∪ {c}) = bc
          ext x
          simp [bc, hba, hbC]
        have hLowerFirst : initialSegment (G.erase b) k = ac := by
          rw [initialSegment_erase_eq_erase_succ_of_mem (by omega) hbTop, hKsucc]
          ext x
          simp only [ac, Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hxb, hxc | hxb' | hxa | hxC⟩
            · exact Or.inr (Or.inl hxc)
            · exact (hxb hxb').elim
            · exact Or.inl hxa
            · exact Or.inr (Or.inr hxC)
          · intro hx
            refine ⟨?_, ?_⟩
            · rintro rfl
              rcases hx with h | h | h
              · exact hba h
              · exact hbc.ne h
              · exact hbC h
            · rcases hx with h | h | h
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inl h
              · exact Or.inr (Or.inr (Or.inr h))
        have hLowerSecond : secondInitialSegment (G.erase b) k = ad := by
          rw [secondInitialSegment_erase_of_mem_initial (by omega) (by omega) hbTop,
            hK, hd]
          ext x
          simp [ad, hba, hbC]
        have hBDabove : bd ∈ layerAbove F b :=
          Finset.mem_filter.mpr ⟨hBD, by simp [bd]⟩
        have hABabove : ab ∈ layerAbove F b :=
          Finset.mem_filter.mpr ⟨hAB, by simp [ab]⟩
        have hBCabove : bc ∈ layerAbove F b :=
          Finset.mem_filter.mpr ⟨hXQ, by simp [bc]⟩
        have hADbelow : ad ∈ layerBelow F b :=
          Finset.mem_filter.mpr ⟨hXP, by
            simp [ad, hba, (hbc.trans hcd).ne, hbC]⟩
        have hACbelow : ac ∈ layerBelow F b :=
          Finset.mem_filter.mpr ⟨hAC, by simp [ac, hba, hbc.ne, hbC]⟩
        have hbarAbove : directBarred (layerAbove F b) A.val = {A.val} ∨
            directBarred (layerAbove F b) A.val = {ab, bc} := by
          apply directBarred_eq_endpoint_or_pair hAabove
          intro Y hY hbadY
          have hbot := direct_link_clique_pair_is_bottom hF hbadY
          rw [hLinkFirst, hLinkSecond] at hbot
          exact hbot
        have hbarBelow : directBarred (layerBelow F b) B.val = {B.val} ∨
            directBarred (layerBelow F b) B.val = {ad, ac} := by
          apply directBarred_eq_endpoint_or_pair hBbelow
          intro Y hY hbadY
          have hbot := direct_lower_clique_pair_is_bottom hF hbadY
          rw [hLowerFirst, hLowerSecond] at hbot
          simpa [Finset.pair_comm] using hbot
        have hBDAB : bd ≠ ab := by
          intro h
          have hdBD : d ∈ bd := by simp [bd]
          have hdAB : d ∉ ab := by simp [ab, hda, hdb, hdC]
          exact hdAB (h ▸ hdBD)
        have hBDBC : bd ≠ bc := by
          intro h
          have hdBD : d ∈ bd := by simp [bd]
          have hdBC : d ∉ bc := by simp [bc, hdb, hdc, hdC]
          exact hdBC (h ▸ hdBD)
        have hABBC : ab ≠ bc := by
          intro h
          have haAB : a ∈ ab := by simp [ab]
          have haBC : a ∉ bc := by simp [bc, hab.ne, (hab.trans hbc).ne, haC]
          exact haBC (h ▸ haAB)
        have hADAC : ad ≠ ac := by
          intro h
          have hdAD : d ∈ ad := by simp [ad]
          have hdAC : d ∉ ac := by simp [ac, hda, hdc, hdC]
          exact hdAC (h ▸ hdAD)
        have hBDAD : (exchangeGraph F).Adj ⟨bd, hBD⟩ ⟨ad, hXP⟩ := by
          simpa [bd, ad, Finset.insert_comm] using
            adjPair b a d hbC haC hdC hba (hbc.trans hcd).ne
              (hab.trans (hbc.trans hcd)).ne hBD hXP
        have hABAD : (exchangeGraph F).Adj ⟨ab, hAB⟩ ⟨ad, hXP⟩ := by
          simpa [ab, ad, Finset.insert_comm] using
            adjPair b d a hbC hdC haC (hbc.trans hcd).ne hba
              hda (by simpa [ab, Finset.insert_comm] using hAB)
              (by simpa [ad, Finset.insert_comm] using hXP)
        have hABAC : (exchangeGraph F).Adj ⟨ab, hAB⟩ ⟨ac, hAC⟩ := by
          simpa [ab, ac, Finset.insert_comm] using
            adjPair b c a hbC hcC haC hbc.ne hba hca
              (by simpa [ab, Finset.insert_comm] using hAB)
              (by simpa [ac, Finset.insert_comm] using hAC)
        have hBCAC : (exchangeGraph F).Adj ⟨bc, hXQ⟩ ⟨ac, hAC⟩ := by
          simpa [bc, ac, Finset.insert_comm] using
            adjPair b a c hbC haC hcC hba hbc.ne (hab.trans hbc).ne
              hXQ hAC
        let R : Finset α → Finset α → Prop := fun Y X =>
          ∃ (hY : Y ∈ layerAbove F b) (hX : X ∈ layerBelow F b),
            (exchangeGraph F).Adj ⟨Y, (Finset.mem_filter.mp hY).1⟩
              ⟨X, (Finset.mem_filter.mp hX).1⟩
        have hR₁₁ : R bd ad := ⟨hBDabove, hADbelow, hBDAD⟩
        have hR₂₁ : R ab ad := ⟨hABabove, hADbelow, hABAD⟩
        have hR₂₂ : R ab ac := ⟨hABabove, hACbelow, hABAC⟩
        have hR₃₂ : R bc ac := ⟨hBCabove, hACbelow, hBCAC⟩
        have rescueN (hpair : directBarred (layerBelow F b) B.val = {ad, ac}) :
            ∃ X, X ∉ directBarred (layerBelow F b) B.val ∧ R bd X ∧ R bc X := by
          have hbadRaw := direct_cliqueSum_of_barred_pair hBbelow hADbelow hACbelow hADAC hpair
          have hbadP := isCliqueSum_map_iso (directLowerGraphIso F b) hbadRaw
          obtain ⟨r, s, hrH, hrOut, hsH, hrow⟩ :=
            direct_layerBelow_cliqueSum_yFamily_row hF ⟨B.val, hBbelow⟩ hbadP
          let H := G.erase b
          have hSmall : initialSegment H (k - 1) = insert a C := by
            rw [show H = G.erase b from rfl,
              initialSegment_erase_eq_self_of_notMem (by omega) hbKpred, hKpred]
          have hUpper : initialSegment H (k + 1) = insert d (insert c (insert a C)) := by
            rw [show H = G.erase b from rfl,
              initialSegment_erase_eq_erase_succ_of_mem (by omega) hbKsucc,
              show k + 1 + 1 = k + 2 by omega]
            change (initialSegment G (k + 2)).erase b = _
            rw [← show U = initialSegment G (k + 2) from rfl, hUform]
            ext x
            simp only [Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨hxb, hxd | hxc | hxb' | hxa | hxC⟩
              · exact Or.inl hxd
              · exact Or.inr (Or.inl hxc)
              · exact (hxb hxb').elim
              · exact Or.inr (Or.inr (Or.inl hxa))
              · exact Or.inr (Or.inr (Or.inr hxC))
            · intro hx
              refine ⟨?_, ?_⟩
              · rintro rfl
                rcases hx with h | h | h | h
                · exact (hbc.trans hcd).ne h
                · exact hbc.ne h
                · exact hba h
                · exact hbC h
              · rcases hx with h | h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          have hsa : s.val ≤ a := by
            have hs : s.val ∈ insert a C := hSmall ▸ hsH
            rcases Finset.mem_insert.mp hs with h | hsC
            · exact h ▸ le_rfl
            · by_contra hnot
              have has : a < s.val := lt_of_not_ge hnot
              exact haC (initialSegment_ambient_lowerClosed hF s.val hsC a has)
          have hCDinner : cd ∈ yInnerArm H k s.val := by
            rw [yInnerArm]
            apply Finset.mem_image.mpr
            refine ⟨a, Finset.mem_filter.mpr ⟨hSmall.symm ▸ (by simp), hsa⟩, ?_⟩
            rw [hUpper]
            ext x
            simp only [cd, Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨hxa, hxd | hxc | hxa' | hxC⟩
              · exact Or.inr (Or.inl hxd)
              · exact Or.inl hxc
              · exact (hxa hxa').elim
              · exact Or.inr (Or.inr hxC)
            · intro hx
              refine ⟨?_, ?_⟩
              · rintro rfl
                rcases hx with h | h | h
                · exact hca h.symm
                · exact hda h.symm
                · exact haC h
              · rcases hx with h | h | h
                · exact Or.inr (Or.inl h)
                · exact Or.inl h
                · exact Or.inr (Or.inr (Or.inr h))
          have hCDbelow : cd ∈ layerBelow F b := by
            rw [hrow, yFamily]
            exact Finset.mem_union_right _ hCDinner
          have hCDout : cd ∉ directBarred (layerBelow F b) B.val := by
            rw [hpair]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h)
            · have hcCD : c ∈ cd := by simp [cd]
              have hcAD : c ∉ ad := by simp [ad, hca, hcd.ne, hcC]
              exact hcAD (h ▸ hcCD)
            · have hdCD : d ∈ cd := by simp [cd]
              have hdAC : d ∉ ac := by simp [ac, hda, hdc, hdC]
              exact hdAC (h ▸ hdCD)
          have hBDCD : (exchangeGraph F).Adj ⟨bd, hBD⟩
              ⟨cd, (Finset.mem_filter.mp hCDbelow).1⟩ := by
            simpa [bd, cd, Finset.insert_comm] using
              adjPair b c d hbC hcC hdC hbc.ne (hbc.trans hcd).ne hcd.ne
                hBD (Finset.mem_filter.mp hCDbelow).1
          have hBCCD : (exchangeGraph F).Adj ⟨bc, hXQ⟩
              ⟨cd, (Finset.mem_filter.mp hCDbelow).1⟩ := by
            simpa [bc, cd, Finset.insert_comm] using
              adjPair b d c hbC hdC hcC (hbc.trans hcd).ne hbc.ne hdc
                hXQ (by simpa [cd, Finset.insert_comm] using
                  (Finset.mem_filter.mp hCDbelow).1)
          exact ⟨cd, hCDout, ⟨hBDabove, hCDbelow, hBDCD⟩,
            ⟨hBCabove, hCDbelow, hBCCD⟩⟩
        have rescueW (hpairA : directBarred (layerAbove F b) A.val = {ab, bc})
            (hsingleB : directBarred (layerBelow F b) B.val = {B.val})
            (hv₁ : ad = B.val) :
            ∃ Y, Y ∉ directBarred (layerAbove F b) A.val ∧ R Y ac := by
          have hbadRaw := direct_cliqueSum_of_barred_pair hAabove hABabove hBCabove hABBC hpairA
          have hbadP := isCliqueSum_map_iso (directLinkGraphIso F b) hbadRaw
          obtain ⟨r, s, hrH, hrOut, hsH, hrow⟩ :=
            direct_link_cliqueSum_yFamily_row hF ⟨A.val, hAabove⟩ hbadP
          let H := G.erase b
          let T := initialSegment H k
          let W := insert b (T.erase s.val)
          have hCoreH : initialSegment H (k - 2) = C := by
            rw [show H = G.erase b from rfl,
              initialSegment_erase_eq_self_of_notMem (by omega) hbC]
          have hTopH : T = ac := by
            rw [show T = initialSegment (G.erase b) k from rfl, hLowerFirst]
          have hTinner : T.erase s.val ∈ yInnerArm H (k - 1) s.val := by
            rw [yInnerArm, show k - 1 + 1 = k by omega,
              show k - 1 - 1 = k - 2 by omega]
            exact Finset.mem_image.mpr ⟨s.val,
              Finset.mem_filter.mpr ⟨hsH, le_rfl⟩, rfl⟩
          have hWabove : W ∈ layerAbove F b := by
            rw [hrow]
            exact Finset.mem_image.mpr ⟨T.erase s.val,
              (by rw [yFamily]; exact Finset.mem_union_right _ hTinner), rfl⟩
          have hsC' : s.val ∈ C := hCoreH ▸ hsH
          have hsW : s.val ∉ W := by simp [W, s.property]
          have hWout : W ∉ directBarred (layerAbove F b) A.val := by
            rw [hpairA]
            have hsAB : s.val ∈ ab := by simp [ab, hsC']
            have hsBC : s.val ∈ bc := by simp [bc, hsC']
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact fun h => h.elim (fun hWAB => hsW (hWAB ▸ hsAB))
              (fun hWBC => hsW (hWBC ▸ hsBC))
          have htarget : ac = insert s.val (W.erase b) := by
            have hbT : b ∉ T := by
              intro hb'
              have hbH := initialSegment_subset H k hb'
              exact (Finset.mem_erase.mp hbH).1 rfl
            have hbNot : b ∉ T.erase s.val := fun hb' => hbT (Finset.mem_erase.mp hb').2
            rw [show W = insert b (T.erase s.val) from rfl,
              Finset.erase_insert hbNot]
            have hsT : s.val ∈ T := initialSegment_mono H (Nat.sub_le k 2) hsH
            rw [Finset.insert_erase hsT, hTopH]
          have hAdj := exchangeGraph_adj_of_replacement
            (Finset.mem_filter.mp hWabove).1 hAC (j := b) (i := s.val)
            (by simp [W]) hsW s.property htarget
          exact ⟨W, hWout, ⟨hWabove, hACbelow, hAdj⟩⟩
        obtain ⟨Y, X, hYout, hXout, hR⟩ := direct_five_path_selection
          (directBarred (layerAbove F b) A.val)
          (directBarred (layerBelow F b) B.val) A.val B.val
          bd ab bc ad ac R hBDAB hBDBC hABBC hADAC hbarAbove hbarBelow
          hR₁₁ hR₂₁ hR₂₂ hR₃₂ rescueN rescueW
        rcases hR with ⟨hY, hX, hAdj⟩
        exact emit hY hX (Or.inr hYout) (Or.inr hXout) hAdj
      · subst e
        have hcTop : c ∈ initialSegment G (k + 1) := by rw [hKsucc]; simp
        have hcKpred : c ∉ initialSegment G (k - 1) := fun h =>
          hcK (initialSegment_mono G (by omega) h)
        have hLinkFirst : insert c (initialSegment (G.erase c) (k - 1)) = ac := by
          rw [initialSegment_erase_eq_self_of_notMem (by omega) hcKpred, hKpred]
          ext x
          simp [ac, Finset.insert_comm]
        have hLinkSecond : insert c (secondInitialSegment (G.erase c) (k - 1)) = bc := by
          have hcK' : c ∉ initialSegment G (k - 1 + 1) := by
            simpa [show k - 1 + 1 = k by omega] using hcK
          rw [secondInitialSegment_erase_of_notMem_initialSucc (by omega) (by omega) hcK']
          rw [secondInitialSegment]
          rw [show k - 1 - 1 = k - 2 by omega,
            show k - 1 + 1 = k by omega]
          change insert c (C ∪ groundPosition G k) = bc
          rw [hb]
          ext x
          simp [bc, Finset.insert_comm]
        have hLowerFirst : initialSegment (G.erase c) k = ab := by
          rw [initialSegment_erase_eq_self_of_notMem (by omega) hcK, hIform]
        have hLowerSecond : secondInitialSegment (G.erase c) k = ad := by
          rw [secondInitialSegment_erase_of_top_initial (by omega) (by omega) hcTop hcK,
            hKpred, hd]
          ext x
          simp [ad, Finset.insert_comm]
        have hBDbelow : bd ∈ layerBelow F c :=
          Finset.mem_filter.mpr ⟨hBD, by simp [bd, hcb, hcd.ne, hcC]⟩
        have hABbelow : ab ∈ layerBelow F c :=
          Finset.mem_filter.mpr ⟨hAB, by simp [ab, hca, hcb, hcC]⟩
        have hADbelow : ad ∈ layerBelow F c :=
          Finset.mem_filter.mpr ⟨hXP, by simp [ad, hca, hcd.ne, hcC]⟩
        have hBCabove : bc ∈ layerAbove F c :=
          Finset.mem_filter.mpr ⟨hXQ, by simp [bc]⟩
        have hACabove : ac ∈ layerAbove F c :=
          Finset.mem_filter.mpr ⟨hAC, by simp [ac]⟩
        have hbarBelow : directBarred (layerBelow F c) B.val = {B.val} ∨
            directBarred (layerBelow F c) B.val = {ab, ad} := by
          apply directBarred_eq_endpoint_or_pair hBbelow
          intro Y hY hbadY
          have hbot := direct_lower_clique_pair_is_bottom hF hbadY
          rw [hLowerFirst, hLowerSecond] at hbot
          exact hbot
        have hbarAbove : directBarred (layerAbove F c) A.val = {A.val} ∨
            directBarred (layerAbove F c) A.val = {bc, ac} := by
          apply directBarred_eq_endpoint_or_pair hAabove
          intro Y hY hbadY
          have hbot := direct_link_clique_pair_is_bottom hF hbadY
          rw [hLinkFirst, hLinkSecond] at hbot
          simpa [Finset.pair_comm] using hbot
        have hBDAB : bd ≠ ab := by
          intro h
          have hdBD : d ∈ bd := by simp [bd]
          have hdAB : d ∉ ab := by simp [ab, hda, hdb, hdC]
          exact hdAB (h ▸ hdBD)
        have hBDAD : bd ≠ ad := by
          intro h
          have hbBD : b ∈ bd := by simp [bd]
          have hbAD : b ∉ ad := by simp [ad, hba, (hbc.trans hcd).ne, hbC]
          exact hbAD (h ▸ hbBD)
        have hABAD : ab ≠ ad := by
          intro h
          have hbAB : b ∈ ab := by simp [ab]
          have hbAD : b ∉ ad := by simp [ad, hba, (hbc.trans hcd).ne, hbC]
          exact hbAD (h ▸ hbAB)
        have hBCAC : bc ≠ ac := by
          intro h
          have hbBC : b ∈ bc := by simp [bc]
          have hbAC : b ∉ ac := by simp [ac, hba, hbc.ne, hbC]
          exact hbAC (h ▸ hbBC)
        have hBCBD : (exchangeGraph F).Adj ⟨bc, hXQ⟩ ⟨bd, hBD⟩ := by
          simpa [bc, bd, Finset.insert_comm] using
            adjPair c d b hcC hdC hbC hcd.ne hcb hdb
              (by simpa [bc, Finset.insert_comm] using hXQ)
              (by simpa [bd, Finset.insert_comm] using hBD)
        have hBCAB : (exchangeGraph F).Adj ⟨bc, hXQ⟩ ⟨ab, hAB⟩ := by
          simpa [bc, ab, Finset.insert_comm] using
            adjPair c a b hcC haC hbC hca hcb hab.ne
              (by simpa [bc, Finset.insert_comm] using hXQ)
              (by simpa [ab, Finset.insert_comm] using hAB)
        have hACAB : (exchangeGraph F).Adj ⟨ac, hAC⟩ ⟨ab, hAB⟩ := by
          simpa [ac, ab, Finset.insert_comm] using
            adjPair c b a hcC hbC haC hcb hca hba
              (by simpa [ac, Finset.insert_comm] using hAC)
              (by simpa [ab, Finset.insert_comm] using hAB)
        have hACAD : (exchangeGraph F).Adj ⟨ac, hAC⟩ ⟨ad, hXP⟩ := by
          simpa [ac, ad, Finset.insert_comm] using
            adjPair c d a hcC hdC haC hcd.ne hca hda
              (by simpa [ac, Finset.insert_comm] using hAC)
              (by simpa [ad, Finset.insert_comm] using hXP)
        let R : Finset α → Finset α → Prop := fun Y X =>
          ∃ (hY : Y ∈ layerBelow F c) (hX : X ∈ layerAbove F c),
            (exchangeGraph F).Adj ⟨X, (Finset.mem_filter.mp hX).1⟩
              ⟨Y, (Finset.mem_filter.mp hY).1⟩
        have hR₁₁ : R bd bc := ⟨hBDbelow, hBCabove, hBCBD⟩
        have hR₂₁ : R ab bc := ⟨hABbelow, hBCabove, hBCAB⟩
        have hR₂₂ : R ab ac := ⟨hABbelow, hACabove, hACAB⟩
        have hR₃₂ : R ad ac := ⟨hADbelow, hACabove, hACAD⟩
        have rescueN (hpair : directBarred (layerAbove F c) A.val = {bc, ac}) :
            ∃ X, X ∉ directBarred (layerAbove F c) A.val ∧ R bd X ∧ R ad X := by
          have hbadRaw := direct_cliqueSum_of_barred_pair hAabove hBCabove hACabove hBCAC hpair
          have hbadP := isCliqueSum_map_iso (directLinkGraphIso F c) hbadRaw
          obtain ⟨r, s, hrH, hrOut, hsH, hrow⟩ :=
            direct_link_cliqueSum_yFamily_row hF ⟨A.val, hAabove⟩ hbadP
          let H := G.erase c
          have hBaseH : initialSegment H (k - 2) = C := by
            rw [show H = G.erase c from rfl,
              initialSegment_erase_eq_self_of_notMem (by omega) hcC]
          have hFirstH : initialSegment H k = ab := by
            rw [show H = G.erase c from rfl, hLowerFirst]
          have hdG : d ∈ G := by
            have hdPos : d ∈ groundPosition G (k + 2) := by simp [hd]
            exact initialSegment_subset G (k + 2) (Finset.mem_sdiff.mp hdPos).1
          have hdH : d ∈ H := Finset.mem_erase.mpr ⟨hdc, hdG⟩
          have hdOut : d ∉ initialSegment H k := by
            rw [hFirstH]
            simp [ab, hda, hdb, hdC]
          have hrG : r.val ∈ G := (Finset.mem_erase.mp hrH).2
          have hrNotK : r.val ∉ initialSegment G k := by
            intro hrK
            apply hrOut
            rw [hFirstH, ← hIform]
            exact hrK
          have hrNotKsucc : r.val ∉ initialSegment G (k + 1) := by
            intro hrKsucc
            have hrPos : r.val ∈ groundPosition G (k + 1) := by
              rw [groundPosition]
              exact Finset.mem_sdiff.mpr ⟨hrKsucc, hrNotK⟩
            have hrc : r.val = c := by simpa [hc] using hrPos
            exact r.property hrc
          have hdle : d ≤ r.val := hd_le_of_notMem hrG hrNotKsucc
          have hCDouter : insert d C ∈ yOuterArm H (k - 1) r.val := by
            rw [yOuterArm, show k - 1 + 1 = k by omega,
              show k - 1 - 1 = k - 2 by omega]
            apply Finset.mem_image.mpr
            exact ⟨d, Finset.mem_filter.mpr ⟨hdH, hdOut, hdle⟩, by rw [hBaseH]⟩
          have hCDfamily : insert d C ∈ yFamily H (k - 1) r.val s.val := by
            rw [yFamily]
            exact Finset.mem_union_left _ (Finset.mem_union_right _ hCDouter)
          have hCDabove : cd ∈ layerAbove F c := by
            rw [hrow]
            exact Finset.mem_image.mpr ⟨insert d C, hCDfamily, by simp [cd]⟩
          have hCDout : cd ∉ directBarred (layerAbove F c) A.val := by
            rw [hpair]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h)
            · have hdCD : d ∈ cd := by simp [cd]
              have hdBC : d ∉ bc := by simp [bc, hdb, hdc, hdC]
              exact hdBC (h ▸ hdCD)
            · have hdCD : d ∈ cd := by simp [cd]
              have hdAC : d ∉ ac := by simp [ac, hda, hdc, hdC]
              exact hdAC (h ▸ hdCD)
          have hCDBD : (exchangeGraph F).Adj
              ⟨cd, (Finset.mem_filter.mp hCDabove).1⟩ ⟨bd, hBD⟩ := by
            simpa [cd, bd, Finset.insert_comm] using
              adjPair c b d hcC hbC hdC hcb hcd.ne (hbc.trans hcd).ne
                (Finset.mem_filter.mp hCDabove).1 hBD
          have hCDAD : (exchangeGraph F).Adj
              ⟨cd, (Finset.mem_filter.mp hCDabove).1⟩ ⟨ad, hXP⟩ := by
            simpa [cd, ad, Finset.insert_comm] using
              adjPair c a d hcC haC hdC hca hcd.ne
                (hab.trans (hbc.trans hcd)).ne
                (Finset.mem_filter.mp hCDabove).1 hXP
          exact ⟨cd, hCDout, ⟨hBDbelow, hCDabove, hCDBD⟩,
            ⟨hADbelow, hCDabove, hCDAD⟩⟩
        have rescueW (hpairB : directBarred (layerBelow F c) B.val = {ab, ad})
            (hsingleA : directBarred (layerAbove F c) A.val = {A.val})
            (hv₁ : bc = A.val) :
            ∃ Y, Y ∉ directBarred (layerBelow F c) B.val ∧ R Y ac := by
          have hbadRaw := direct_cliqueSum_of_barred_pair hBbelow hABbelow hADbelow hABAD hpairB
          have hbadP := isCliqueSum_map_iso (directLowerGraphIso F c) hbadRaw
          obtain ⟨r, s, hrH, hrOut, hsH, hrow⟩ :=
            direct_layerBelow_cliqueSum_yFamily_row hF ⟨B.val, hBbelow⟩ hbadP
          let H := G.erase c
          let Z := insert r.val (initialSegment H (k - 1))
          have hSmall : initialSegment H (k - 1) = insert a C := by
            rw [show H = G.erase c from rfl,
              initialSegment_erase_eq_self_of_notMem (by omega) hcKpred, hKpred]
          have hTop : initialSegment H (k + 1) = insert d (insert b (insert a C)) := by
            rw [show H = G.erase c from rfl,
              initialSegment_erase_eq_erase_succ_of_mem (by omega) hcTop,
              show k + 1 + 1 = k + 2 by omega]
            change (initialSegment G (k + 2)).erase c = _
            rw [← show U = initialSegment G (k + 2) from rfl, hUform]
            ext x
            simp only [Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨hxc, hxd | hxc' | hxb | hxa | hxC⟩
              · exact Or.inl hxd
              · exact (hxc hxc').elim
              · exact Or.inr (Or.inl hxb)
              · exact Or.inr (Or.inr (Or.inl hxa))
              · exact Or.inr (Or.inr (Or.inr hxC))
            · intro hx
              refine ⟨?_, ?_⟩
              · rintro rfl
                rcases hx with h | h | h | h
                · exact hcd.ne h
                · exact hcb h
                · exact hca h
                · exact hcC h
              · rcases hx with h | h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          have hZouter : Z ∈ yOuterArm H k r.val := by
            rw [yOuterArm]
            exact Finset.mem_image.mpr ⟨r.val,
              Finset.mem_filter.mpr ⟨hrH, hrOut, le_rfl⟩, rfl⟩
          have hZbelow : Z ∈ layerBelow F c := by
            rw [hrow, yFamily]
            exact Finset.mem_union_left _ (Finset.mem_union_right _ hZouter)
          have hrZ : r.val ∈ Z := by simp [Z]
          have hrAB : r.val ∉ ab := by
            intro hr
            apply hrOut
            rw [hTop]
            simp only [Finset.mem_insert]
            rcases (by simpa [ab] using hr) with h | h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr h))
          have hrAD : r.val ∉ ad := by
            intro hr
            apply hrOut
            rw [hTop]
            simp only [Finset.mem_insert]
            rcases (by simpa [ad] using hr) with h | h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr h))
          have hZout : Z ∉ directBarred (layerBelow F c) B.val := by
            rw [hpairB]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact fun h => h.elim (fun hZAB => hrAB (hZAB ▸ hrZ))
              (fun hZAD => hrAD (hZAD ▸ hrZ))
          have hrBase : r.val ∉ initialSegment H (k - 1) := fun hr =>
            hrOut (initialSegment_mono H (by omega) hr)
          have hcZ : c ∉ Z := by
            intro hcZ
            rcases Finset.mem_insert.mp hcZ with hcr | hcBase
            · exact r.property hcr.symm
            · have hcH := initialSegment_subset H (k - 1) hcBase
              exact (Finset.mem_erase.mp hcH).1 rfl
          have htarget : ac = insert c (Z.erase r.val) := by
            rw [show Z = insert r.val (initialSegment H (k - 1)) from rfl,
              Finset.erase_insert hrBase, hSmall]
            ext x
            simp [ac, Finset.insert_comm]
          have hAdj0 := exchangeGraph_adj_of_replacement
            (Finset.mem_filter.mp hZbelow).1 hAC (j := r.val) (i := c)
            hrZ hcZ r.property.symm htarget
          exact ⟨Z, hZout, ⟨hZbelow, hACabove, hAdj0.symm⟩⟩
        obtain ⟨Y, X, hYout, hXout, hR⟩ := direct_five_path_selection
          (directBarred (layerBelow F c) B.val)
          (directBarred (layerAbove F c) A.val) B.val A.val
          bd ab ad bc ac R hBDAB hBDAD hABAD hBCAC hbarBelow hbarAbove
          hR₁₁ hR₂₁ hR₂₂ hR₃₂ rescueN rescueW
        rcases hR with ⟨hY, hX, hAdj⟩
        exact emit hX hY (Or.inr hXout) (Or.inr hYout) hAdj
      · subst e
        have hdK : d ∉ initialSegment G k := fun h =>
          hdKsucc (initialSegment_mono G (by omega) h)
        have hdKpred : d ∉ initialSegment G (k - 1) := fun h =>
          hdK (initialSegment_mono G (by omega) h)
        have hLinkFirst : insert d (initialSegment (G.erase d) (k - 1)) = ad := by
          rw [initialSegment_erase_eq_self_of_notMem (by omega) hdKpred, hKpred]
          ext x
          simp [ad, Finset.insert_comm]
        have hLinkSecond : insert d (secondInitialSegment (G.erase d) (k - 1)) = bd := by
          have hdK' : d ∉ initialSegment G (k - 1 + 1) := by
            simpa [show k - 1 + 1 = k by omega] using hdK
          rw [secondInitialSegment_erase_of_notMem_initialSucc (by omega) (by omega) hdK']
          rw [secondInitialSegment,
            show k - 1 - 1 = k - 2 by omega,
            show k - 1 + 1 = k by omega]
          change insert d (C ∪ groundPosition G k) = bd
          rw [hb]
          ext x
          simp [bd, Finset.insert_comm]
        have hLowerFirst : initialSegment (G.erase d) k = ab := by
          rw [initialSegment_erase_eq_self_of_notMem (by omega) hdK, hIform]
        have hLowerSecond : secondInitialSegment (G.erase d) k = ac := by
          rw [secondInitialSegment_erase_of_notMem_initialSucc (by omega) (by omega) hdKsucc,
            hMform]
        have hBCbelow : bc ∈ layerBelow F d :=
          Finset.mem_filter.mpr ⟨hXQ, by simp [bc, hdb, hdc, hdC]⟩
        have hABbelow : ab ∈ layerBelow F d :=
          Finset.mem_filter.mpr ⟨hAB, by simp [ab, hda, hdb, hdC]⟩
        have hACbelow : ac ∈ layerBelow F d :=
          Finset.mem_filter.mpr ⟨hAC, by simp [ac, hda, hdc, hdC]⟩
        have hBDabove : bd ∈ layerAbove F d :=
          Finset.mem_filter.mpr ⟨hBD, by simp [bd]⟩
        have hADabove : ad ∈ layerAbove F d :=
          Finset.mem_filter.mpr ⟨hXP, by simp [ad]⟩
        have hbarBelow : directBarred (layerBelow F d) B.val = {B.val} ∨
            directBarred (layerBelow F d) B.val = {ab, ac} := by
          apply directBarred_eq_endpoint_or_pair hBbelow
          intro Y hY hbadY
          have hbot := direct_lower_clique_pair_is_bottom hF hbadY
          rw [hLowerFirst, hLowerSecond] at hbot
          exact hbot
        have hbarAbove : directBarred (layerAbove F d) A.val = {A.val} ∨
            directBarred (layerAbove F d) A.val = {bd, ad} := by
          apply directBarred_eq_endpoint_or_pair hAabove
          intro Y hY hbadY
          have hbot := direct_link_clique_pair_is_bottom hF hbadY
          rw [hLinkFirst, hLinkSecond] at hbot
          simpa [Finset.pair_comm] using hbot
        have hBCAB : bc ≠ ab := by
          intro h
          have hcBC : c ∈ bc := by simp [bc]
          have hcAB : c ∉ ab := by simp [ab, hca, hcb, hcC]
          exact hcAB (h ▸ hcBC)
        have hBCAC : bc ≠ ac := by
          intro h
          have hbBC : b ∈ bc := by simp [bc]
          have hbAC : b ∉ ac := by simp [ac, hba, hbc.ne, hbC]
          exact hbAC (h ▸ hbBC)
        have hABAC : ab ≠ ac := by
          intro h
          have hbAB : b ∈ ab := by simp [ab]
          have hbAC : b ∉ ac := by simp [ac, hba, hbc.ne, hbC]
          exact hbAC (h ▸ hbAB)
        have hBDAD : bd ≠ ad := by
          intro h
          have hbBD : b ∈ bd := by simp [bd]
          have hbAD : b ∉ ad := by simp [ad, hba, (hbc.trans hcd).ne, hbC]
          exact hbAD (h ▸ hbBD)
        have hBDBC : (exchangeGraph F).Adj ⟨bd, hBD⟩ ⟨bc, hXQ⟩ := by
          simpa [bd, bc, Finset.insert_comm] using
            adjPair d c b hdC hcC hbC hdc hdb hcb
              (by simpa [bd, Finset.insert_comm] using hBD)
              (by simpa [bc, Finset.insert_comm] using hXQ)
        have hBDAB : (exchangeGraph F).Adj ⟨bd, hBD⟩ ⟨ab, hAB⟩ := by
          simpa [bd, ab, Finset.insert_comm] using
            adjPair d a b hdC haC hbC hda hdb hab.ne
              (by simpa [bd, Finset.insert_comm] using hBD)
              (by simpa [ab, Finset.insert_comm] using hAB)
        have hADAB : (exchangeGraph F).Adj ⟨ad, hXP⟩ ⟨ab, hAB⟩ := by
          simpa [ad, ab, Finset.insert_comm] using
            adjPair d b a hdC hbC haC hdb hda hba
              (by simpa [ad, Finset.insert_comm] using hXP)
              (by simpa [ab, Finset.insert_comm] using hAB)
        have hADAC : (exchangeGraph F).Adj ⟨ad, hXP⟩ ⟨ac, hAC⟩ := by
          simpa [ad, ac, Finset.insert_comm] using
            adjPair d c a hdC hcC haC hdc hda hca
              (by simpa [ad, Finset.insert_comm] using hXP)
              (by simpa [ac, Finset.insert_comm] using hAC)
        let R : Finset α → Finset α → Prop := fun Y X =>
          ∃ (hY : Y ∈ layerBelow F d) (hX : X ∈ layerAbove F d),
            (exchangeGraph F).Adj ⟨X, (Finset.mem_filter.mp hX).1⟩
              ⟨Y, (Finset.mem_filter.mp hY).1⟩
        have hR₁₁ : R bc bd := ⟨hBCbelow, hBDabove, hBDBC⟩
        have hR₂₁ : R ab bd := ⟨hABbelow, hBDabove, hBDAB⟩
        have hR₂₂ : R ab ad := ⟨hABbelow, hADabove, hADAB⟩
        have hR₃₂ : R ac ad := ⟨hACbelow, hADabove, hADAC⟩
        have rescueN (hpair : directBarred (layerAbove F d) A.val = {bd, ad}) :
            ∃ X, X ∉ directBarred (layerAbove F d) A.val ∧ R bc X ∧ R ac X := by
          have hbadRaw := direct_cliqueSum_of_barred_pair hAabove hBDabove hADabove hBDAD hpair
          have hbadP := isCliqueSum_map_iso (directLinkGraphIso F d) hbadRaw
          obtain ⟨r, s, hrH, hrOut, hsH, hrow⟩ :=
            direct_link_cliqueSum_yFamily_row hF ⟨A.val, hAabove⟩ hbadP
          let H := G.erase d
          have hBaseH : initialSegment H (k - 2) = C := by
            rw [show H = G.erase d from rfl,
              initialSegment_erase_eq_self_of_notMem (by omega) hdC]
          have hFirstH : initialSegment H k = ab := by
            rw [show H = G.erase d from rfl, hLowerFirst]
          have hcG : c ∈ G := by
            have hcPos : c ∈ groundPosition G (k + 1) := by simp [hc]
            exact initialSegment_subset G (k + 1) (Finset.mem_sdiff.mp hcPos).1
          have hcH : c ∈ H := Finset.mem_erase.mpr ⟨hcd.ne, hcG⟩
          have hcOut : c ∉ initialSegment H k := by
            rw [hFirstH]
            simp [ab, hca, hcb, hcC]
          have hrG : r.val ∈ G := (Finset.mem_erase.mp hrH).2
          have hrNotK : r.val ∉ initialSegment G k := by
            intro hrK
            apply hrOut
            rw [hFirstH, ← hIform]
            exact hrK
          have hcle : c ≤ r.val := hc_le_of_notMem hrG hrNotK
          have hCDouter : insert c C ∈ yOuterArm H (k - 1) r.val := by
            rw [yOuterArm, show k - 1 + 1 = k by omega,
              show k - 1 - 1 = k - 2 by omega]
            apply Finset.mem_image.mpr
            exact ⟨c, Finset.mem_filter.mpr ⟨hcH, hcOut, hcle⟩, by rw [hBaseH]⟩
          have hCDfamily : insert c C ∈ yFamily H (k - 1) r.val s.val := by
            rw [yFamily]
            exact Finset.mem_union_left _ (Finset.mem_union_right _ hCDouter)
          have hCDabove : cd ∈ layerAbove F d := by
            rw [hrow]
            exact Finset.mem_image.mpr ⟨insert c C, hCDfamily,
              by simp [cd, Finset.insert_comm]⟩
          have hCDout : cd ∉ directBarred (layerAbove F d) A.val := by
            rw [hpair]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h)
            · have hcCD : c ∈ cd := by simp [cd]
              have hcBD : c ∉ bd := by simp [bd, hcb, hcd.ne, hcC]
              exact hcBD (h ▸ hcCD)
            · have hcCD : c ∈ cd := by simp [cd]
              have hcAD : c ∉ ad := by simp [ad, hca, hcd.ne, hcC]
              exact hcAD (h ▸ hcCD)
          have hCDBC : (exchangeGraph F).Adj
              ⟨cd, (Finset.mem_filter.mp hCDabove).1⟩ ⟨bc, hXQ⟩ := by
            simpa [cd, bc, Finset.insert_comm] using
              adjPair d b c hdC hbC hcC hdb hdc hbc.ne
                (by simpa [cd, Finset.insert_comm] using
                  (Finset.mem_filter.mp hCDabove).1)
                hXQ
          have hCDAC : (exchangeGraph F).Adj
              ⟨cd, (Finset.mem_filter.mp hCDabove).1⟩ ⟨ac, hAC⟩ := by
            simpa [cd, ac, Finset.insert_comm] using
              adjPair d a c hdC haC hcC hda hdc (hab.trans hbc).ne
                (by simpa [cd, Finset.insert_comm] using
                  (Finset.mem_filter.mp hCDabove).1)
                hAC
          exact ⟨cd, hCDout, ⟨hBCbelow, hCDabove, hCDBC⟩,
            ⟨hACbelow, hCDabove, hCDAC⟩⟩
        have rescueW (hpairB : directBarred (layerBelow F d) B.val = {ab, ac})
            (hsingleA : directBarred (layerAbove F d) A.val = {A.val})
            (hv₁ : bd = A.val) :
            ∃ Y, Y ∉ directBarred (layerBelow F d) B.val ∧ R Y ad := by
          have hbadRaw := direct_cliqueSum_of_barred_pair hBbelow hABbelow hACbelow hABAC hpairB
          have hbadP := isCliqueSum_map_iso (directLowerGraphIso F d) hbadRaw
          obtain ⟨r, s, hrH, hrOut, hsH, hrow⟩ :=
            direct_layerBelow_cliqueSum_yFamily_row hF ⟨B.val, hBbelow⟩ hbadP
          let H := G.erase d
          let Z := insert r.val (initialSegment H (k - 1))
          have hSmall : initialSegment H (k - 1) = insert a C := by
            rw [show H = G.erase d from rfl,
              initialSegment_erase_eq_self_of_notMem (by omega) hdKpred, hKpred]
          have hTop : initialSegment H (k + 1) = insert c (insert b (insert a C)) := by
            rw [show H = G.erase d from rfl,
              initialSegment_erase_eq_self_of_notMem (by omega) hdKsucc, hKsucc]
          have hZouter : Z ∈ yOuterArm H k r.val := by
            rw [yOuterArm]
            exact Finset.mem_image.mpr ⟨r.val,
              Finset.mem_filter.mpr ⟨hrH, hrOut, le_rfl⟩, rfl⟩
          have hZbelow : Z ∈ layerBelow F d := by
            rw [hrow, yFamily]
            exact Finset.mem_union_left _ (Finset.mem_union_right _ hZouter)
          have hrZ : r.val ∈ Z := by simp [Z]
          have hrAB : r.val ∉ ab := by
            intro hr
            apply hrOut
            rw [hTop]
            simp only [Finset.mem_insert]
            rcases (by simpa [ab] using hr) with h | h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr h))
          have hrAC : r.val ∉ ac := by
            intro hr
            apply hrOut
            rw [hTop]
            simp only [Finset.mem_insert]
            rcases (by simpa [ac] using hr) with h | h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr h))
          have hZout : Z ∉ directBarred (layerBelow F d) B.val := by
            rw [hpairB]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact fun h => h.elim (fun hZAB => hrAB (hZAB ▸ hrZ))
              (fun hZAC => hrAC (hZAC ▸ hrZ))
          have hrBase : r.val ∉ initialSegment H (k - 1) := fun hr =>
            hrOut (initialSegment_mono H (by omega) hr)
          have hdZ : d ∉ Z := by
            intro hdZ
            rcases Finset.mem_insert.mp hdZ with hdr | hdBase
            · exact r.property hdr.symm
            · have hdH := initialSegment_subset H (k - 1) hdBase
              exact (Finset.mem_erase.mp hdH).1 rfl
          have htarget : ad = insert d (Z.erase r.val) := by
            rw [show Z = insert r.val (initialSegment H (k - 1)) from rfl,
              Finset.erase_insert hrBase, hSmall]
            ext x
            simp [ad, Finset.insert_comm]
          have hAdj0 := exchangeGraph_adj_of_replacement
            (Finset.mem_filter.mp hZbelow).1 hXP (j := r.val) (i := d)
            hrZ hdZ r.property.symm htarget
          exact ⟨Z, hZout, ⟨hZbelow, hADabove, hAdj0.symm⟩⟩
        obtain ⟨Y, X, hYout, hXout, hR⟩ := direct_five_path_selection
          (directBarred (layerBelow F d) B.val)
          (directBarred (layerAbove F d) A.val) B.val A.val
          bc ab ac bd ad R hBCAB hBCAC hABAC hBDAD hbarBelow hbarAbove
          hR₁₁ hR₂₁ hR₂₂ hR₃₂ rescueN rescueW
        rcases hR with ⟨hY, hX, hAdj⟩
        exact emit hX hY (Or.inr hXout) (Or.inr hYout) hAdj
    · /- Far above the middle: an allowed containing member has at least three
         distinct downward targets, while at most two of them are barred. -/
      obtain ⟨W, hWabove, hWa⟩ := exists_directAllowed hAabove
      have hWF : W ∈ F := (Finset.mem_filter.mp hWabove).1
      have heW : e ∈ W := (Finset.mem_filter.mp hWabove).2
      let D := U \ W
      have hInterLt : (W ∩ U).card < W.card := by
        apply Finset.card_lt_card
        refine ⟨Finset.inter_subset_left, ?_⟩
        intro hback
        have : e ∈ W ∩ U := hback heW
        exact heU (Finset.mem_inter.mp this).2
      have hInterLe : (W ∩ U).card ≤ k - 1 := by
        have hWcard := hF.2.1 W hWF
        omega
      have hDcard : 3 ≤ D.card := by
        have hcard := Finset.card_sdiff (s := W) (t := U)
        change D.card = U.card - (W ∩ U).card at hcard
        omega
      let targets : Finset (Finset α) := D.image fun x => insert x (W.erase e)
      have htarget_inj : Set.InjOn (fun x => insert x (W.erase e)) D := by
        intro x hx y hy hEq
        have hxW : x ∉ W := (Finset.mem_sdiff.mp hx).2
        exact (Finset.insert_inj (fun h => hxW (Finset.mem_of_mem_erase h))).mp hEq
      have htargetsCard : targets.card = D.card :=
        Finset.card_image_of_injOn htarget_inj
      have htargetsThree : 3 ≤ targets.card := by omega
      have htargetsSub : targets ⊆ layerBelow F e := by
        intro X hX
        obtain ⟨x, hxD, rfl⟩ := Finset.mem_image.mp hX
        have hxU : x ∈ U := (Finset.mem_sdiff.mp hxD).1
        have hxW : x ∉ W := (Finset.mem_sdiff.mp hxD).2
        have hxe : x < e := by
          rcases lt_trichotomy x e with h | h | h
          · exact h
          · exact (hxW (h ▸ heW)).elim
          · exact (heU (initialSegment_ambient_lowerClosed hF x hxU e h)).elim
        have hXF : insert x (W.erase e) ∈ F := hF.2.2 W hWF x e heW hxe hxW
        exact Finset.mem_filter.mpr ⟨hXF, by
          intro hem
          rcases Finset.mem_insert.mp hem with hex | hbase
          · exact hxe.ne' hex
          · exact (Finset.notMem_erase e W) hbase⟩
      have hnsub : ¬ targets ⊆ directBarred (layerBelow F e) B.val := by
        intro hsub
        have hle := Finset.card_le_card hsub
        have hbar := directBarred_card_le_two hBbelow
        omega
      obtain ⟨X, hXt, hXout⟩ := Finset.not_subset.mp hnsub
      have hXbelow := htargetsSub hXt
      obtain ⟨x, hxD, hXform⟩ := Finset.mem_image.mp hXt
      have hxW : x ∉ W := (Finset.mem_sdiff.mp hxD).2
      have hxe : x ≠ e := fun h => hxW (h ▸ heW)
      have hAdj := exchangeGraph_adj_of_replacement hWF
        (Finset.mem_filter.mp hXbelow).1 heW hxW hxe hXform.symm
      exact emit hWabove hXbelow hWa (Or.inr hXout) hAdj

/-- The crossing lemma, proved directly by the three kinds of Lemma 7.5. -/
theorem crossingLemma_direct {F : Finset (Finset α)} {κ : ℕ} (hF : IsShifted F κ)
    {A B : ExchangeV F} (hAB : A ≠ B) (hnotexc : ¬ IsCliqueSum F A B)
    (e : α) (heA : e ∈ A.val) (heB : e ∉ B.val) :
    ∃ Y X : Finset α, ∃ ξ : α,
      Y ∈ layerAbove F e ∧ X ∈ layerBelow F e ∧
      ξ ≠ e ∧ ξ ∉ Y ∧ X = insert ξ (Y.erase e) ∧
      ((layerAbove F e).card = 1 ∨
        (Y ≠ A.val ∧ ∀ (hA : A.val ∈ layerAbove F e) (hY : Y ∈ layerAbove F e),
          ¬ IsCliqueSum (layerAbove F e) ⟨A.val, hA⟩ ⟨Y, hY⟩)) ∧
      ((layerBelow F e).card = 1 ∨
        (X ≠ B.val ∧ ∀ (hB : B.val ∈ layerBelow F e) (hX : X ∈ layerBelow F e),
          ¬ IsCliqueSum (layerBelow F e) ⟨B.val, hB⟩ ⟨X, hX⟩)) := by
  classical
  have hAabove : A.val ∈ layerAbove F e := Finset.mem_filter.mpr ⟨A.prop, heA⟩
  have hBbelow : B.val ∈ layerBelow F e := Finset.mem_filter.mpr ⟨B.prop, heB⟩
  have finish (hcross : HasAllowedCrossing F A.val B.val e) :
      ∃ Y X : Finset α, ∃ ξ : α,
        Y ∈ layerAbove F e ∧ X ∈ layerBelow F e ∧
        ξ ≠ e ∧ ξ ∉ Y ∧ X = insert ξ (Y.erase e) ∧
        ((layerAbove F e).card = 1 ∨
          (Y ≠ A.val ∧ ∀ (hA : A.val ∈ layerAbove F e)
            (hY : Y ∈ layerAbove F e),
            ¬ IsCliqueSum (layerAbove F e) ⟨A.val, hA⟩ ⟨Y, hY⟩)) ∧
        ((layerBelow F e).card = 1 ∨
          (X ≠ B.val ∧ ∀ (hB : B.val ∈ layerBelow F e)
            (hX : X ∈ layerBelow F e),
            ¬ IsCliqueSum (layerBelow F e) ⟨B.val, hB⟩ ⟨X, hX⟩)) := by
    rcases hcross with ⟨Y, X, ξ, hY, hX, hξe, hξY, hform, hYa, hXa⟩
    exact ⟨Y, X, ξ, hY, hX, hξe, hξY, hform,
      (directAllowed_iff_statement hY).mp hYa,
      (directAllowed_iff_statement hX).mp hXa⟩
  have complete_case
      (hcomplete : ∀ P Q : ExchangeV F, P ≠ Q → (exchangeGraph F).Adj P Q) :
      HasAllowedCrossing F A.val B.val e := by
    obtain ⟨Y, hY, hYa⟩ := exists_directAllowed hAabove
    obtain ⟨X, hX, hXa⟩ := exists_directAllowed hBbelow
    have hYX : Y ≠ X := by
      intro h
      exact (Finset.mem_filter.mp hX).2 (h ▸ (Finset.mem_filter.mp hY).2)
    have hAdj := hcomplete
      ⟨Y, (Finset.mem_filter.mp hY).1⟩ ⟨X, (Finset.mem_filter.mp hX).1⟩
      (fun h => hYX (congrArg Subtype.val h))
    obtain ⟨ξ, hξe, hξY, hform⟩ := replacement_of_adj_between_layers hF hY hX hAdj
    exact ⟨Y, X, ξ, hY, hX, hξe, hξY, hform, hYa, hXa⟩
  by_cases hsmall : κ ≤ 1 ∨ (usedGround F).card ≤ κ + 1
  · exact finish (complete_case (complete_of_small_ground hF hsmall))
  · have hk : 2 ≤ κ := by omega
    have hground : κ + 2 ≤ (usedGround F).card := by omega
    rcases threeKinds_direct hF hk hground with hcomplete | hy | hj
    · exact finish (complete_case hcomplete.2)
    · obtain ⟨_hXP, _hXQ, _hXJ, r, s, hrG, hrU, hsC, hclass⟩ := hy
      exact finish (direct_yFamily_crossing hF hnotexc heA heB hk hground hrG hrU hsC hclass)
    · exact finish (direct_XJ_crossing hF heA heB hk hground hj.2.2.1)

end Brualdi.RealizationGraph.QStar
