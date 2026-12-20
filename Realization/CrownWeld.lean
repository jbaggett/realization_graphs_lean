/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.Ledger
import Realization.CrownBase

/-!
# Lemma 3.2 through the printed crown weld

This file formalizes the proof printed in `SEC_BIPARTITE.md`.  The crown contains a spanning
rank-three weld whose three blocks, in their printed cyclic orders, are

* `B₁ = (l₁,r₂,l₃,r₄)`,
* `B₂ = (l₅,r₆,l₂,r₁)`, and
* `B₃ = (l₄,r₃,l₆,r₅)`.

Each block is a rank-two weld of two `K₂`s.  In the coordinates below, both the matching between
the two edges in a block and every matching between two blocks flip the last `Fin 2` coordinate.
The finite placement and adjacency facts are checked by the kernel.  All path-cover conclusions
come from `thm15_rank3`; the exhaustive crown certificate `crown_spanning2_laceable` is not used.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

namespace Brualdi.RealizationGraph

open Brualdi.Ledger

abbrev K2Graph : SimpleGraph (Fin 2) := ⊤

/-- The involution used by every printed perfect matching. -/
def flipTwo : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

/-- The matching between the two `K₂` leaves of each four-cycle. -/
def crownInnerMatching (_ _ : Fin 2) : Fin 2 ≃ Fin 2 := flipTwo

/-- A printed four-cycle, presented as a weld of two copies of `K₂`. -/
abbrev crownBlockGraph : SimpleGraph (Fin 2 × Fin 2) :=
  weldGraph 2 (fun _ => K2Graph) crownInnerMatching

/-- Between every pair of printed blocks, the matching fixes the leaf coordinate and flips the
last coordinate. -/
def crownOuterMatching (_ _ : Fin 3) : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) :=
  (Equiv.refl (Fin 2)).prodCongr flipTwo

/-- The explicit rank-three weld displayed in the printed proof. -/
abbrev printedCrownWeld : SimpleGraph (Fin 3 × (Fin 2 × Fin 2)) :=
  weldGraph 3 (fun _ => crownBlockGraph) crownOuterMatching

/-- The printed placement.  Crown vertices `0,…,5` are `l₁,…,l₆`, and vertices `6,…,11`
are `r₁,…,r₆`. -/
def printedCrownPlaceCoord (i : Fin 3) (a b : Fin 2) : CrownV :=
  match i.1, a.1, b.1 with
  | 0, 0, 0 => 0
  | 0, 0, _ => 7
  | 0, _, 0 => 2
  | 0, _, _ => 9
  | 1, 0, 0 => 4
  | 1, 0, _ => 11
  | 1, _, 0 => 1
  | 1, _, _ => 6
  | _, 0, 0 => 3
  | _, 0, _ => 8
  | _, _, 0 => 5
  | _, _, _ => 10

/-- Inverse to `printedCrownPlaceCoord`. -/
def printedCrownUnplace (v : CrownV) : Fin 3 × (Fin 2 × Fin 2) :=
  match v.1 with
  | 0 => (0, 0, 0)
  | 1 => (1, 1, 0)
  | 2 => (0, 1, 0)
  | 3 => (2, 0, 0)
  | 4 => (1, 0, 0)
  | 5 => (2, 1, 0)
  | 6 => (1, 1, 1)
  | 7 => (0, 0, 1)
  | 8 => (2, 0, 1)
  | 9 => (0, 1, 1)
  | 10 => (2, 1, 1)
  | _ => (1, 0, 1)

/-- The printed block table as a vertex equivalence. -/
def printedCrownPlace : (Fin 3 × (Fin 2 × Fin 2)) ≃ CrownV where
  toFun x := printedCrownPlaceCoord x.1 x.2.1 x.2.2
  invFun := printedCrownUnplace
  left_inv := by decide
  right_inv := by decide

/-- The same-carrier spanning subgraph of the crown obtained from the printed weld. -/
def crownWeldSubgraph : SimpleGraph CrownV :=
  printedCrownWeld.map printedCrownPlace.toEmbedding

/-- The tautological relabeling from the same-carrier subgraph back to the explicit weld. -/
def crownWeldSubgraphIso : crownWeldSubgraph ≃g printedCrownWeld :=
  (SimpleGraph.Iso.map printedCrownPlace printedCrownWeld).symm

private theorem crownInnerMatching_coherent :
    ∀ i j, crownInnerMatching j i = (crownInnerMatching i j).symm := by
  intro i j
  apply Equiv.ext
  intro x
  fin_cases x <;> rfl

private theorem crownOuterMatching_coherent :
    ∀ i j, crownOuterMatching j i = (crownOuterMatching i j).symm := by
  intro i j
  apply Equiv.ext
  rintro ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> rfl

private instance : DecidableRel printedCrownWeld.Adj := by
  intro x y
  unfold printedCrownWeld crownBlockGraph weldGraph K2Graph
  infer_instance

private theorem printedCrownPlace_adj {x y : Fin 3 × (Fin 2 × Fin 2)}
    (hxy : printedCrownWeld.Adj x y) :
    crownGraph.Adj (printedCrownPlace x) (printedCrownPlace y) := by
  revert x y
  decide

private theorem crownWeldSubgraph_le : crownWeldSubgraph ≤ crownGraph := by
  intro u v huv
  change (printedCrownWeld.map printedCrownPlace.toEmbedding).Adj u v at huv
  rw [SimpleGraph.map_adj] at huv
  obtain ⟨x, y, hxy, rfl, rfl⟩ := huv
  exact printedCrownPlace_adj hxy

/-- **Statement (1).**  The crown contains the printed explicit rank-three weld as a spanning
subgraph.  Since `crownWeldSubgraph` has the same vertex type as the crown, `≤` is precisely the
spanning-subgraph assertion. -/
theorem crown_spanning_rank3_weld :
    crownWeldSubgraph ≤ crownGraph ∧
      Nonempty (crownWeldSubgraph ≃g printedCrownWeld) :=
  ⟨crownWeldSubgraph_le, ⟨crownWeldSubgraphIso⟩⟩

/-! ## The rank-one leaves `K₂ □ T` -/

/-- The displayed identification `K₂ ≅ CT₂`. -/
def finTwoPermEquiv : Fin 2 ≃ Equiv.Perm (Fin 2) where
  toFun i := if i = 0 then 1 else Equiv.swap 0 1
  invFun σ := if σ = 1 then 0 else 1
  left_inv := by decide
  right_inv := by decide

/-- The graph isomorphism `K₂ ≅ CT₂`. -/
def k2CT2Iso : K2Graph ≃g CompleteTranspositionGraph 2 where
  toEquiv := finTwoPermEquiv
  map_rel_iff' := by decide

/-- Multiplication on the right by the one-vertex graph changes no graph. -/
def boxProdPUnitIso (G : SimpleGraph (Fin 2)) :
    (G □ (⊥ : SimpleGraph PUnit)) ≃g G where
  toEquiv := Equiv.prodUnique (Fin 2) PUnit
  map_rel_iff' := by
    rintro ⟨x, u⟩ ⟨y, v⟩
    simp [SimpleGraph.boxProd_adj]

/-- For every CT-product `T`, the leaf `K₂ □ T` is the CT-product with a leading rank `2`. -/
def k2CTProductIso : ∀ ranks : List Nat,
    (K2Graph □ CTProductGraph ranks) ≃g CTProductGraph (2 :: ranks)
  | [] => (boxProdPUnitIso K2Graph).trans k2CT2Iso
  | a :: tail => boxProdCongrRight k2CT2Iso (CTProductGraph (a :: tail))

/-- The leaf coloring pulled back from the standard CT-product coloring. -/
def ctK2LeafColor (ranks : List Nat) : Fin 2 × CTProductVertex ranks → Bool :=
  fun x => CTProductColor (2 :: ranks) (k2CTProductIso ranks x)

private theorem ctProduct_proper_all (ranks : List Nat)
    (hall : ∀ a ∈ ranks, 2 ≤ a) :
    IsProper2Coloring (CTProductGraph ranks) (CTProductColor ranks) := by
  cases ranks with
  | nil =>
      intro u v huv
      simp [CTProductGraph] at huv
  | cons a tail =>
      exact (ctProduct_equitable_aux (a :: tail) (by simp) hall).1

private theorem ctTwoCons_hamLaceable (ranks : List Nat)
    (hall : ∀ a ∈ ranks, 2 ≤ a) :
    IsHamLaceable (CTProductGraph (2 :: ranks)) (CTProductColor (2 :: ranks)) := by
  have hall' : ∀ a ∈ (2 :: ranks), 2 ≤ a := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · exact hall a ha
  have hEq := ctProduct_equitable_aux (2 :: ranks) (by simp) hall'
  cases ranks with
  | nil =>
      apply laceable_card_two (CTProductColor [2])
      · change Fintype.card (Equiv.Perm (Fin 2)) = 2
        rw [Fintype.card_perm, Fintype.card_fin]
        decide
      · change ∃ u v : Equiv.Perm (Fin 2), (CompleteTranspositionGraph 2).Adj u v
        refine ⟨1, Equiv.swap 0 1, ?_⟩
        change (SimpleGraph.fromRel _).Adj _ _
        rw [SimpleGraph.fromRel_adj]
        refine ⟨by decide, Or.inl ?_⟩
        simp only [inv_one, one_mul]
        exact ⟨0, 1, by decide, rfl⟩
  | cons a tail =>
      have ha : 2 ≤ a := hall a (by simp)
      have hEven : Even (Fintype.card (CTProductVertex (a :: tail))) := by
        simpa [Nat.card_eq_fintype_card] using (ctProductVertex_card_even (hd := a) (tl := tail) ha)
      have hPos : 0 < Fintype.card (CTProductVertex (a :: tail)) :=
        Fintype.card_pos_iff.mpr (ctProductVertex_nonempty (a :: tail) (by simp))
      have hTwo : 2 ≤ Fintype.card (CTProductVertex (a :: tail)) := by
        rcases hEven with ⟨k, hk⟩
        omega
      have hFour : 4 ≤ Fintype.card (CTProductVertex (2 :: a :: tail)) := by
        change 4 ≤ Fintype.card (Equiv.Perm (Fin 2) × CTProductVertex (a :: tail))
        rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
        norm_num
        omega
      exact paired_two_opposite_to_hamLaceable hEq
        (ctProduct_paired_two_of_ranks (2 :: a :: tail) (by simp) hall') hFour

private theorem ctK2Leaf_tree (ranks : List Nat) (hall : ∀ a ∈ ranks, 2 ≤ a) :
    IsColemanTree (K2Graph □ CTProductGraph ranks) 1 := by
  let e := k2CTProductIso ranks
  have hall' : ∀ a ∈ (2 :: ranks), 2 ≤ a := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · exact hall a ha
  have hEq := ctProduct_equitable_aux (2 :: ranks) (by simp) hall'
  have hNonempty : Nonempty (CTProductVertex (2 :: ranks)) :=
    ctProductVertex_nonempty (2 :: ranks) (by simp)
  have hSurj : Function.Surjective (CTProductColor (2 :: ranks)) :=
    surjective_of_equitable_nonempty hEq hNonempty
  refine IsColemanTree.base (Or.inr ⟨ctK2LeafColor ranks, ?_, ?_, ?_⟩) ?_
  · intro u v huv
    exact hEq.1 (e u) (e v) (e.map_rel_iff.mpr huv)
  · intro b
    obtain ⟨y, hy⟩ := hSurj b
    refine ⟨e.symm y, ?_⟩
    simp [ctK2LeafColor, e, hy]
  · exact hamLaceable_iso e (ctTwoCons_hamLaceable ranks hall)
  · right
    rw [Nat.card_congr e.toEquiv]
    exact ctProductVertex_card_even (hd := 2) (tl := ranks) (by omega)

/-! ## Lifting the printed weld by `T` -/

/-- The product coloring on `T □ crown`. -/
def ctCrownBoxColor (ranks : List Nat) : CTProductVertex ranks × CrownV → Bool :=
  fun x => Bool.xor (CTProductColor ranks x.1) (crownColor x.2)

private theorem productMatching_coherent {I W X : Type} {M : I → I → (W ≃ W)}
    (hM : ∀ i j, M j i = (M i j).symm) :
    ∀ i j, (M j i).prodCongr (Equiv.refl X) =
      ((M i j).prodCongr (Equiv.refl X)).symm := by
  intro i j
  rw [hM i j]
  exact Equiv.ext (fun _ => rfl)

private theorem crownBlock_product_tree (ranks : List Nat)
    (hall : ∀ a ∈ ranks, 2 ≤ a) :
    IsColemanTree (crownBlockGraph □ CTProductGraph ranks) 2 := by
  exact IsColemanTree.weld (by omega) (by omega)
    (fun _ => by simpa using ctK2Leaf_tree ranks hall)
    (productMatching_coherent (X := CTProductVertex ranks) crownInnerMatching_coherent)
    (weldBoxProd 2 (fun _ => K2Graph) crownInnerMatching (CTProductGraph ranks))

private def ctCrownSubgraphWeldIso (ranks : List Nat) :
    (CTProductGraph ranks □ crownWeldSubgraph) ≃g
      weldGraph 3
        (fun _ => crownBlockGraph □ CTProductGraph ranks)
        (fun i j => (crownOuterMatching i j).prodCongr
          (Equiv.refl (CTProductVertex ranks))) :=
  (SimpleGraph.boxProdComm (CTProductGraph ranks) crownWeldSubgraph).trans
    ((boxProdCongrRight crownWeldSubgraphIso (CTProductGraph ranks)).trans
      (weldBoxProd 3 (fun _ => crownBlockGraph) crownOuterMatching
        (CTProductGraph ranks)))

private theorem crownWeldSubgraph_proper :
    IsProper2Coloring crownWeldSubgraph crownColor := by
  intro u v huv
  exact (crownWeldSubgraph_le huv).1

/-- **Statement (2).**  Multiplying the printed spanning subgraph by an arbitrary normalized
CT-product gives precisely the rank-three Coleman tree required by the welding theorem, and the
ambient product coloring is proper. -/
theorem ctProduct_crown_spanning_weld (ranks : List Nat)
    (hall : ∀ a ∈ ranks, 2 ≤ a) :
    IsColemanTree (CTProductGraph ranks □ crownWeldSubgraph) 3 ∧
      IsProper2Coloring (CTProductGraph ranks □ crownWeldSubgraph)
        (ctCrownBoxColor ranks) := by
  constructor
  · exact IsColemanTree.weld (by omega) (by omega)
      (fun _ => by simpa using crownBlock_product_tree ranks hall)
      (productMatching_coherent (X := CTProductVertex ranks) crownOuterMatching_coherent)
      (ctCrownSubgraphWeldIso ranks)
  · exact boxProd_proper_color (ctProduct_proper_all ranks hall) crownWeldSubgraph_proper

private theorem boxProd_mono_right {V W : Type} (G : SimpleGraph V)
    {H H' : SimpleGraph W} (h : H ≤ H') : G □ H ≤ G □ H' := by
  intro x y hxy
  rcases hxy with ⟨hadj, hsnd⟩ | ⟨hadj, hfst⟩
  · exact Or.inl ⟨hadj, hsnd⟩
  · exact Or.inr ⟨h hadj, hfst⟩

private theorem pairedKDPC_mono {V : Type} {G H : SimpleGraph V} (hle : G ≤ H)
    {col : V → Bool} {k : Nat} (h : IsPairedKDPCForOpposite G col k) :
    IsPairedKDPCForOpposite H col k := by
  intro s t hd
  obtain ⟨p, hpath, hcover, hdisj⟩ := h s t hd
  refine ⟨fun i => (p i).mapLe hle, fun i => ?_, fun x => ?_, fun i j hij x => ?_⟩
  · exact SimpleGraph.Walk.IsPath.mk'
      (by rw [SimpleGraph.Walk.support_mapLe_eq_support]; exact (hpath i).support_nodup)
  · obtain ⟨i, hi⟩ := hcover x
    exact ⟨i, by rwa [SimpleGraph.Walk.support_mapLe_eq_support]⟩
  · rw [SimpleGraph.Walk.support_mapLe_eq_support,
      SimpleGraph.Walk.support_mapLe_eq_support]
    exact hdisj i j hij x

/-- Lemma 3.2 in the paired-demand predicate: `T □ crown` is paired 2-DPC for every normalized
CT-product `T`, including the empty product `K₁`. -/
theorem lemma_3_2_paired_two (ranks : List Nat)
    (hall : ∀ a ∈ ranks, 2 ≤ a) :
    IsPairedKDPCForOpposite (CTProductGraph ranks □ crownGraph)
      (ctCrownBoxColor ranks) 2 := by
  obtain ⟨hTree, hProper⟩ := ctProduct_crown_spanning_weld ranks hall
  exact pairedKDPC_mono
    (boxProd_mono_right (CTProductGraph ranks) crownWeldSubgraph_le)
    (thm15_rank3 _ _ hTree hProper)

/-- **Statement (3), Lemma 3.2 in the predicate consumed by `TheoremOne.lean`.** -/
theorem lemma_3_2_spanning2_laceable (ranks : List Nat)
    (hall : ∀ a ∈ ranks, 2 ≤ a) :
    IsSpanning2DPCOpposite (CTProductGraph ranks □ crownGraph)
      (ctCrownBoxColor ranks) :=
  spanning2_of_paired_two_opposite (lemma_3_2_paired_two ranks hall)

/-- Removing the one-vertex factor gives the crown-only consequence of the printed proof. -/
def punitBoxProdIso (G : SimpleGraph CrownV) :
    ((⊥ : SimpleGraph PUnit) □ G) ≃g G where
  toEquiv := Equiv.uniqueProd CrownV PUnit
  map_rel_iff' := by
    rintro ⟨u, x⟩ ⟨v, y⟩
    simp [SimpleGraph.boxProd_adj]

/-- The crown is spanning-2-laceable by the weld proof, without the exhaustive crown check. -/
theorem crown_spanning2_laceable_weld :
    IsSpanning2DPCOpposite crownGraph crownColor := by
  apply spanning2_of_paired_two_opposite
  apply pairedKDPC_iso (punitBoxProdIso crownGraph).symm crownColor
    (ctCrownBoxColor [])
  · intro v
    have hpair : (punitBoxProdIso crownGraph).symm v = (PUnit.unit, v) := rfl
    rw [hpair]
    simp [ctCrownBoxColor, CTProductColor]
  · exact lemma_3_2_paired_two [] (by simp)

#print axioms crown_spanning_rank3_weld
#print axioms ctProduct_crown_spanning_weld
#print axioms lemma_3_2_paired_two
#print axioms lemma_3_2_spanning2_laceable
#print axioms crown_spanning2_laceable_weld

end Brualdi.RealizationGraph
