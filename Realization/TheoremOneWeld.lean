/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import Realization.CrownWeld
import Realization.TheoremOne

/-!
# Theorem 3.1 through the printed crown-product route

`TheoremOne.lean` predates the printed proof of Theorem 3.1.  Its crown branch starts with the
exhaustive crown certificate and multiplies the complete-transposition factors onto the crown one
at a time.  Here the classification is instead followed exactly as in `SEC_BIPARTITE.md`:

* the crown-free branch uses `ctProduct_paired_two_of_ranks` through the existing CT-product
  theorem;
* the crown branch is transported to `CTProductGraph ranks □ crownGraph` and discharged in one
  step by `lemma_3_2_paired_two`, the printed weld formalized in `CrownWeld.lean`.

The only locally repeated support is support that is private in `TheoremOne.lean`: maximal
Hamiltonicity of the empty CT-product, properness/equitability of the crown coloring, and the
nonemptiness/cardinality bookkeeping needed to descend from the paired property to
Hamilton-laceability.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

namespace Brualdi.RealizationGraph

open Brualdi.Ledger

universe u

section ProductBalance

open SimpleGraph

/-! Balance of a box product.  Proved here so that this module depends on nothing outside the
realization development and its posted companion. -/

/-- The xor colouring splits `W₁ × W₂` by whether the two coordinates agree.  Stated as a card
    identity because that is what both balance proofs below consume. -/
private theorem card_xor_false_weld {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂]
    (colA : W₁ → Bool) (colB : W₂ → Bool) :
    Fintype.card {p : W₁ × W₂ // (Bool.xor (colA p.1) (colB p.2)) = false}
      = Fintype.card {x : W₁ // colA x = false} * Fintype.card {y : W₂ // colB y = false}
        + Fintype.card {x : W₁ // colA x = true} * Fintype.card {y : W₂ // colB y = true} := by
  classical
  simp only [Fintype.card_subtype]
  rw [← Finset.card_product, ← Finset.card_product, ← Finset.card_union_of_disjoint]
  · apply Finset.card_bij (fun p _ => (p.1, p.2))
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and]
      revert hp; cases colA a <;> cases colB b <;> simp
    · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h; exact h
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp
      refine ⟨(a, b), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  · rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1.1] at h2; exact Bool.false_ne_true h2.1

private theorem card_xor_true_weld {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂]
    (colA : W₁ → Bool) (colB : W₂ → Bool) :
    Fintype.card {p : W₁ × W₂ // (Bool.xor (colA p.1) (colB p.2)) = true}
      = Fintype.card {x : W₁ // colA x = false} * Fintype.card {y : W₂ // colB y = true}
        + Fintype.card {x : W₁ // colA x = true} * Fintype.card {y : W₂ // colB y = false} := by
  classical
  simp only [Fintype.card_subtype]
  rw [← Finset.card_product, ← Finset.card_product, ← Finset.card_union_of_disjoint]
  · apply Finset.card_bij (fun p _ => (p.1, p.2))
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and]
      revert hp; cases colA a <;> cases colB b <;> simp
    · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h; exact h
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp
      refine ⟨(a, b), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  · rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1.1] at h2; exact Bool.false_ne_true h2.1

/-- **M2 — balance is closed under the box product.**  `SECTION5` §6: "if the factor color-class
    sizes are `p,p` and `q,q`, each product color has `pq + pq = 2pq` vertices."

    This is what lets Corollary 4.2 be applied a second time.  Note the arithmetic needs BOTH
    factors balanced — with classes `p₀,p₁` and `q₀,q₁` the two product classes are `p₀q₀ + p₁q₁`
    and `p₀q₁ + p₁q₀`, which differ by `(p₀ − p₁)(q₀ − q₁)`. -/
private theorem boxProd_equitable_weld {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂]
    [DecidableEq W₁] [DecidableEq W₂] {A : SimpleGraph W₁} {B : SimpleGraph W₂} {colA : W₁ → Bool}
    {colB : W₂ → Bool} (hA : IsEquitableBipartite A colA) (hB : IsEquitableBipartite B colB) :
    IsEquitableBipartite (A □ B) (fun p => Bool.xor (colA p.1) (colB p.2)) := by
  refine ⟨fun p q hpq => boxProd_proper_color (fun u v h => hA.1 u v h) (fun u v h => hB.1 u v h)
    p q hpq, ?_⟩
  rw [card_xor_false_weld, card_xor_true_weld, hA.2, hB.2]

end ProductBalance

/-! ## Reassociating the classified crown product -/

/-- The recursive crown product used by Barrus's classification is the same Cartesian product as
`CTProductGraph ranks □ crownGraph`, up to the unavoidable reassociation of product carriers. -/
def ctCrownProductBoxIso : ∀ ranks : List Nat,
    CTCrownProductGraph ranks ≃g (CTProductGraph ranks □ crownGraph)
  | [] => (punitBoxProdIso crownGraph).symm
  | [_] => RelIso.refl _
  | a :: b :: tail =>
      (Brualdi.RealizationGraph.Prism.boxProdCongr (RelIso.refl _)
        (ctCrownProductBoxIso (b :: tail))).trans
        (SimpleGraph.boxProdAssoc (CompleteTranspositionGraph a)
          (CTProductGraph (b :: tail)) crownGraph).symm

/-! ## The two normalized product families -/

private theorem empty_ctProduct_mh_weld : IsMH (CTProductGraph []) := by
  change IsMH (⊥ : SimpleGraph PUnit)
  exact Or.inl fun u v huv => (huv (Subsingleton.elim u v)).elim

private theorem crown_proper_weld : IsProper2Coloring crownGraph crownColor := by
  intro u v huv
  exact huv.1

private theorem crown_equitable_weld : IsEquitableBipartite crownGraph crownColor := by
  refine ⟨crown_proper_weld, ?_⟩
  decide

private theorem ctProductVertex_nonempty_weld : ∀ ranks : List Nat,
    Nonempty (CTProductVertex ranks)
  | [] => ⟨PUnit.unit⟩
  | a :: tail => ctProductVertex_nonempty (a :: tail) (by simp)

private def punitCrownColorFiberEquiv (b : Bool) :
    {x : PUnit.{1} × CrownV // crownColor x.2 = b} ≃ {v : CrownV // crownColor v = b} where
  toFun x := ⟨x.1.2, x.2⟩
  invFun v := ⟨(PUnit.unit, v.1), v.2⟩
  left_inv := by
    intro x
    apply Subtype.ext
    exact Prod.ext (Subsingleton.elim _ _) rfl
  right_inv := by
    intro v
    rfl

private theorem ctProduct_crown_equitable_weld (ranks : List Nat)
    (hall : ∀ a ∈ ranks, 2 ≤ a) :
    IsEquitableBipartite (CTProductGraph ranks □ crownGraph)
      (ctCrownBoxColor ranks) := by
  cases ranks with
  | nil =>
      refine ⟨?_, ?_⟩
      · exact boxProd_proper_color
          (by
            intro u v huv
            simp [CTProductGraph] at huv)
          crown_proper_weld
      · change
          Fintype.card {x : PUnit.{1} × CrownV // crownColor x.2 = false} =
            Fintype.card {x : PUnit.{1} × CrownV // crownColor x.2 = true}
        calc
          _ = Fintype.card {v : CrownV // crownColor v = false} :=
            Fintype.card_congr (punitCrownColorFiberEquiv false)
          _ = Fintype.card {v : CrownV // crownColor v = true} := crown_equitable_weld.2
          _ = _ := (Fintype.card_congr (punitCrownColorFiberEquiv true)).symm
  | cons a tail =>
      change IsEquitableBipartite (CTProductGraph (a :: tail) □ crownGraph)
        (fun p => Bool.xor (CTProductColor (a :: tail) p.1) (crownColor p.2))
      exact boxProd_equitable_weld
        (ctProduct_equitable_aux (a :: tail) (by simp) hall)
        crown_equitable_weld

private theorem ctProduct_crown_card_four_weld (ranks : List Nat) :
    4 ≤ Fintype.card (CTProductVertex ranks × CrownV) := by
  have hpos : 0 < Fintype.card (CTProductVertex ranks) :=
    Fintype.card_pos_iff.mpr (ctProductVertex_nonempty_weld ranks)
  rw [Fintype.card_prod]
  change 4 ≤ Fintype.card (CTProductVertex ranks) * 12
  omega

private theorem ctProduct_crown_maximally_hamiltonian_weld (ranks : List Nat)
    (hall : ∀ a ∈ ranks, 2 ≤ a) :
    IsMH (CTProductGraph ranks □ crownGraph) := by
  classical
  have hEq := ctProduct_crown_equitable_weld ranks hall
  have hNonempty : Nonempty (CTProductVertex ranks × CrownV) := by
    obtain ⟨x⟩ := ctProductVertex_nonempty_weld ranks
    exact ⟨(x, 0)⟩
  exact Or.inr ⟨ctCrownBoxColor ranks, hEq.1,
    surjective_of_equitable_nonempty hEq hNonempty,
    paired_two_opposite_to_hamLaceable hEq
      (lemma_3_2_paired_two ranks hall)
      (ctProduct_crown_card_four_weld ranks)⟩

/-- The crown-product family in Barrus's classification is maximally Hamiltonian by the single
printed weld of Lemma 3.2, rather than by multiplying factors onto a certified crown. -/
theorem ctCrownProduct_maximally_hamiltonian_weld (ranks : List Nat)
    (hall : ∀ a ∈ ranks, 2 ≤ a) :
    IsMH (CTCrownProductGraph ranks) :=
  isMH_iso (ctCrownProductBoxIso ranks)
    (ctProduct_crown_maximally_hamiltonian_weld ranks hall)

/-- The two normalized families in Barrus's classification, proved by the printed product route. -/
theorem barrus_products_maximally_hamiltonian_weld :
    BarrusProductsMaximallyHamiltonian :=
  ⟨empty_ctProduct_mh_weld, ctProduct_maximally_hamiltonian,
    ctCrownProduct_maximally_hamiltonian_weld⟩

/-! ## Theorem 3.1 and Corollary 3.3 -/

/-- Theorem 3.1, with the crown branch supplied by the printed weld proof of Lemma 3.2. -/
theorem theorem_one_weld {V : Type u} [Fintype V] [DecidableEq V] (d : V → ℕ)
    (htriangleFree : IsTriangleFreeRealizationGraph d) :
    IsMaximallyHamiltonianRealizationGraph d := by
  classical
  by_cases hempty : IsEmpty (Realization d)
  · refine Or.inl ?_
    intro G _ _
    exact (hempty.false G).elim
  · have hgraphical : Nonempty (Realization d) := not_isEmpty_iff.mp hempty
    exact barrus_theorem9_triangle_free_classification d hgraphical htriangleFree
      barrus_products_maximally_hamiltonian_weld

/-- Corollary 3.3, with the crown branch transported directly to Lemma 3.2's product. -/
theorem corollary_3_3_weld {V : Type u} [Fintype V] [DecidableEq V] (d : V → ℕ)
    [Fintype (Realization d)]
    (hbip : IsBipartiteRealizationGraph d) (hcard : 2 ≤ Fintype.card (Realization d)) :
    ∃ col : Realization d → Bool, IsProper2Coloring (RealizationGraph d) col ∧
      IsSpanning2DPCOpposite (RealizationGraph d) col := by
  classical
  have hgraphical : Nonempty (Realization d) :=
    Fintype.card_pos_iff.mp (by omega)
  obtain ⟨ranks, hall, hprod | hcrown⟩ :=
    barrus_theorem9_bipartite_classification d hgraphical hbip
  · obtain ⟨e⟩ := hprod
    have hne : ranks ≠ [] := by
      intro hranks
      subst ranks
      have hcards : Fintype.card (Realization d) = Fintype.card (CTProductVertex []) :=
        Fintype.card_congr e.toEquiv
      simp [CTProductVertex] at hcards
      omega
    let col : Realization d → Bool := fun x => CTProductColor ranks (e x)
    have hproper : IsProper2Coloring (RealizationGraph d) col := by
      intro x y hxy
      exact (ctProduct_equitable_aux ranks hne hall).1 (e x) (e y)
        (e.map_adj_iff.mpr hxy)
    refine ⟨col, hproper, spanning2_iso_invariant e (fun _ => rfl) ?_⟩
    exact spanning2_of_paired_two_opposite
      (ctProduct_paired_two_of_ranks ranks hne hall)
  · obtain ⟨e⟩ := hcrown
    let e' : RealizationGraph d ≃g (CTProductGraph ranks □ crownGraph) :=
      e.trans (ctCrownProductBoxIso ranks)
    let col : Realization d → Bool := fun x => ctCrownBoxColor ranks (e' x)
    have hproper : IsProper2Coloring (RealizationGraph d) col := by
      intro x y hxy
      exact (ctProduct_crown_equitable_weld ranks hall).1 (e' x) (e' y)
        (e'.map_adj_iff.mpr hxy)
    exact ⟨col, hproper, spanning2_iso_invariant e' (fun _ => rfl)
      (lemma_3_2_spanning2_laceable ranks hall)⟩

#print axioms theorem_one_weld
#print axioms theorem_one
#print axioms corollary_3_3_weld
#print axioms corollary_3_3

end Brualdi.RealizationGraph
