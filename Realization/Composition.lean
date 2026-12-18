/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import Realization.SBPlusOrd

/-!
# (DEC): the composition form of Tyshkevich decomposability

WHY THIS FILE EXISTS.  `SBPlusOrd.TyshkevichDecomposable` carries decomposability in the
REALIZATION-WISE form — *some realization of `d` splits* — while Section 4.2 of the manuscript
states it through the COMPOSITION of degree sequences, `d = d₁ ∘ d₂`.  Until 2026-09-19 the paper
recorded the identification of the two as unformalized, and Section 11.1 carried it as the one
hypothesis whose agreement with the kernel's was established on the page rather than in the kernel.

The manuscript now proves the equivalence as **(DEC)** of Section 4.2.  This module is the formal
counterpart.  A decoupled adversary checked the mathematics on 2026-09-18: both directions hold, the
two readings are equivalent rather than ordered by strength, and an enumeration of every labeled
graph through six vertices (32,768 graphs, 6,944 labeled degree functions) found no witness that
works in one realization of a degree function and fails in another.

DESIGN.  Everything lives on one ground `V`, so the left factor's ground is `Yᶜ` and the right
factor's is `Y`.  The two factor degree functions are BOUND VARIABLES related to `d` additively:

    d u = dL u + |Y|   for u ∈ A,      d u = dL u   for u ∈ Yᶜ ∖ A,      d u = dR u + |A|  for u ∈ Y.

⚠ The relations are stated as ADDITIONS on purpose.  Writing them as `dL u = d u - |Y|` would use
truncated `ℕ` subtraction, which cannot go negative and would therefore make the predicate EASIER to
satisfy than the manuscript's — the same trap recorded for `residualDegree` in row 3.7's neighborhood.

⚠ KERNEL STATUS.  `tyshkevichComposes_iff_decomposable` below is proved from the definitions; this
module can be added to the audited surface when the baseline is next regenerated.
-/

namespace Brualdi.RealizationGraph.Composition

open Brualdi.RealizationGraph
open Brualdi.RealizationGraph.SBPlusOrd

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A graph on `V` whose edges all lie inside `S`, realizing `f` at every vertex of `S`.  This is
how a FACTOR appears when both factors are carried on the common ground: the right factor is a
`PartRealization Y dR`, the left a `PartRealization Yᶜ dL` with a prescribed split. -/
structure PartRealization (S : Finset V) (f : V → ℕ) where
  graph : SimpleGraph V
  adjDecidable : DecidableRel graph.Adj
  /-- No edge leaves `S`, so the two factors of a composition do not interfere. -/
  supported : ∀ u w, graph.Adj u w → u ∈ S ∧ w ∈ S
  degree_eq : letI := adjDecidable; ∀ u ∈ S, graph.degree u = f u

/-- **(DEC), the composition form.**  `d` is a nontrivial Tyshkevich composition: the ground splits
into `Yᶜ` and `Y`, both nonempty, the left part splits further into a clique side `A` and an
independent side `Yᶜ ∖ A`, and each factor degree function is realized on its own side.

Manuscript §4.2: *"To form `d_1 ∘ d_2`, take a realization of each and join every vertex of `A` to
every vertex of `Y`"*, with the composition nontrivial when both grounds are nonempty. -/
def TyshkevichComposes (d : V → ℕ) : Prop :=
  ∃ (A Y : Finset V) (dL dR : V → ℕ),
    A ⊆ Yᶜ ∧ Y.Nonempty ∧ (Yᶜ : Finset V).Nonempty ∧
    (∀ u ∈ A, d u = dL u + Y.card) ∧
    (∀ u ∈ Yᶜ \ A, d u = dL u) ∧
    (∀ u ∈ Y, d u = dR u + A.card) ∧
    (∃ L : PartRealization (Yᶜ : Finset V) dL,
        L.graph.IsClique (A : Set V) ∧
        ∀ u ∈ Yᶜ \ A, ∀ w ∈ Yᶜ \ A, ¬ L.graph.Adj u w) ∧
    Nonempty (PartRealization Y dR)

/-- Keep exactly the edges of `G` whose two endpoints lie in `S`, while retaining the ambient
vertex type. -/
private def restrictGraph (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj u w := G.Adj u w ∧ u ∈ S ∧ w ∈ S
  symm := by
    constructor
    rintro u w ⟨huw, hu, hw⟩
    exact ⟨huw.symm, hw, hu⟩
  loopless := by
    constructor
    intro u huu
    exact G.irrefl huu.1

private instance restrictGraph.instDecidableRel (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : DecidableRel (restrictGraph G S).Adj :=
  fun u w => inferInstanceAs (Decidable (G.Adj u w ∧ u ∈ S ∧ w ∈ S))

private theorem restrictGraph_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u : V) (hu : u ∈ S) :
    (restrictGraph G S).neighborFinset u = G.neighborFinset u ∩ S := by
  ext w
  simp [SimpleGraph.mem_neighborFinset, restrictGraph, hu]

/-- Put the two common-ground factor graphs together and add the complete join from `A` to `Y`. -/
private def compositionGraph (A Y : Finset V) (hAY : A ⊆ Yᶜ)
    (L R : SimpleGraph V) : SimpleGraph V where
  Adj u w :=
    L.Adj u w ∨ R.Adj u w ∨ (u ∈ A ∧ w ∈ Y) ∨ (u ∈ Y ∧ w ∈ A)
  symm := by
    constructor
    intro u w huw
    rcases huw with hL | hR | hcross | hcross
    · exact Or.inl hL.symm
    · exact Or.inr (Or.inl hR.symm)
    · exact Or.inr (Or.inr (Or.inr ⟨hcross.2, hcross.1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hcross.2, hcross.1⟩))
  loopless := by
    constructor
    intro u huu
    rcases huu with hL | hR | hcross | hcross
    · exact L.irrefl hL
    · exact R.irrefl hR
    · exact (Finset.mem_compl.mp (hAY hcross.1)) hcross.2
    · exact (Finset.mem_compl.mp (hAY hcross.2)) hcross.1

/-- **(DEC) of Section 4.2.**  The manuscript's composition form of decomposability and the
development's realization-wise form agree.

Forward: given the two factors, join every vertex of `A` to every vertex of `Y`; the result realizes
`d` and exhibits the split witness.  Backward: given a realization `G` with witness `(A, C)`,
restrict to `Cᶜ` and to `C` and correct the degrees; neither direction needs Tyshkevich's
canonicity nor the all-realizations forcing argument of Theorem 4.2. -/
theorem tyshkevichComposes_iff_decomposable {d : V → ℕ} :
    TyshkevichComposes d ↔ TyshkevichDecomposable d := by
  classical
  constructor
  · rintro ⟨A, Y, dL, dR, hAY, hY, hYc, hdA, hdB, hdY,
      ⟨L, hAclique, hBindep⟩, ⟨R⟩⟩
    letI : DecidableRel L.graph.Adj := L.adjDecidable
    letI : DecidableRel R.graph.Adj := R.adjDecidable
    let K : SimpleGraph V := compositionGraph A Y hAY L.graph R.graph
    let hKdec : DecidableRel K.Adj := Classical.decRel _
    letI : DecidableRel K.Adj := hKdec
    have hdegree (u : V) : K.degree u = d u := by
      by_cases huY : u ∈ Y
      · have hN : K.neighborFinset u = R.graph.neighborFinset u ∪ A := by
          ext w
          simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset]
          constructor
          · intro huw
            change (compositionGraph A Y hAY L.graph R.graph).Adj u w at huw
            rcases huw with hL | hR | hcross | hcross
            · exact ((Finset.mem_compl.mp (L.supported u w hL).1) huY).elim
            · exact Or.inl hR
            · exact ((Finset.mem_compl.mp (hAY hcross.1)) huY).elim
            · exact Or.inr hcross.2
          · rintro (hR | hwA)
            · change (compositionGraph A Y hAY L.graph R.graph).Adj u w
              exact Or.inr (Or.inl hR)
            · change (compositionGraph A Y hAY L.graph R.graph).Adj u w
              exact Or.inr (Or.inr (Or.inr ⟨huY, hwA⟩))
        have hdisj : Disjoint (R.graph.neighborFinset u) A := by
          rw [Finset.disjoint_left]
          intro w hwR hwA
          have hwY := (R.supported u w (by
            simpa only [SimpleGraph.mem_neighborFinset] using hwR)).2
          exact (Finset.mem_compl.mp (hAY hwA)) hwY
        rw [← K.card_neighborFinset_eq_degree, hN,
          Finset.card_union_of_disjoint hdisj, R.graph.card_neighborFinset_eq_degree,
          R.degree_eq u huY, ← hdY u huY]
      · have huYc : u ∈ Yᶜ := Finset.mem_compl.mpr huY
        by_cases huA : u ∈ A
        · have hN : K.neighborFinset u = L.graph.neighborFinset u ∪ Y := by
            ext w
            simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset]
            constructor
            · intro huw
              change (compositionGraph A Y hAY L.graph R.graph).Adj u w at huw
              rcases huw with hL | hR | hcross | hcross
              · exact Or.inl hL
              · exact (huY (R.supported u w hR).1).elim
              · exact Or.inr hcross.2
              · exact (huY hcross.1).elim
            · rintro (hL | hwY)
              · change (compositionGraph A Y hAY L.graph R.graph).Adj u w
                exact Or.inl hL
              · change (compositionGraph A Y hAY L.graph R.graph).Adj u w
                exact Or.inr (Or.inr (Or.inl ⟨huA, hwY⟩))
          have hdisj : Disjoint (L.graph.neighborFinset u) Y := by
            rw [Finset.disjoint_left]
            intro w hwL hwY
            have hwYc := (L.supported u w (by
              simpa only [SimpleGraph.mem_neighborFinset] using hwL)).2
            exact (Finset.mem_compl.mp hwYc) hwY
          rw [← K.card_neighborFinset_eq_degree, hN,
            Finset.card_union_of_disjoint hdisj, L.graph.card_neighborFinset_eq_degree,
            L.degree_eq u huYc, ← hdA u huA]
        · have huB : u ∈ Yᶜ \ A := Finset.mem_sdiff.mpr ⟨huYc, huA⟩
          have hN : K.neighborFinset u = L.graph.neighborFinset u := by
            ext w
            simp only [SimpleGraph.mem_neighborFinset]
            constructor
            · intro huw
              change (compositionGraph A Y hAY L.graph R.graph).Adj u w at huw
              rcases huw with hL | hR | hcross | hcross
              · exact hL
              · exact (huY (R.supported u w hR).1).elim
              · exact (huA hcross.1).elim
              · exact (huY hcross.1).elim
            · intro hL
              change (compositionGraph A Y hAY L.graph R.graph).Adj u w
              exact Or.inl hL
          rw [← K.card_neighborFinset_eq_degree, hN,
            L.graph.card_neighborFinset_eq_degree, L.degree_eq u huYc, ← hdB u huB]
    let G : Realization d :=
      { graph := K
        adjDecidable := hKdec
        degree_eq := hdegree }
    refine ⟨G, A, Y, hY, hYc, hAY, ?_, ?_, ?_, ?_⟩
    · intro u hu v hv huv
      change (compositionGraph A Y hAY L.graph R.graph).Adj u v
      exact Or.inl (hAclique hu hv huv)
    · intro u hu v hv huv
      have hu' := Finset.mem_sdiff.mp hu
      have hv' := Finset.mem_sdiff.mp hv
      change (compositionGraph A Y hAY L.graph R.graph).Adj u v at huv
      rcases huv with hL | hR | hcross | hcross
      · exact hBindep u hu v hv hL
      · exact (Finset.mem_compl.mp hu'.1) (R.supported u v hR).1
      · exact hu'.2 hcross.1
      · exact (Finset.mem_compl.mp hu'.1) hcross.1
    · intro a ha y hy
      change (compositionGraph A Y hAY L.graph R.graph).Adj a y
      exact Or.inr (Or.inr (Or.inl ⟨ha, hy⟩))
    · intro b hb y hy hby
      have hb' := Finset.mem_sdiff.mp hb
      change (compositionGraph A Y hAY L.graph R.graph).Adj b y at hby
      rcases hby with hL | hR | hcross | hcross
      · exact (Finset.mem_compl.mp (L.supported b y hL).2) hy
      · exact (Finset.mem_compl.mp hb'.1) (R.supported b y hR).1
      · exact hb'.2 hcross.1
      · exact (Finset.mem_compl.mp hb'.1) hcross.1
  · rintro ⟨G, A, C, hC, hCc, hAC, hAclique, hBindep, hcomplete, hanticomplete⟩
    letI : DecidableRel G.graph.Adj := G.adjDecidable
    let dL : V → ℕ := fun u => (G.graph.neighborFinset u ∩ Cᶜ).card
    let dR : V → ℕ := fun u => (G.graph.neighborFinset u ∩ C).card
    have hsplit (u : V) : G.graph.degree u =
        (G.graph.neighborFinset u ∩ Cᶜ).card +
          (G.graph.neighborFinset u ∩ C).card := by
      rw [← G.graph.card_neighborFinset_eq_degree]
      have hC' : (G.graph.neighborFinset u).filter (fun z => z ∈ C) =
          G.graph.neighborFinset u ∩ C := Finset.filter_mem_eq_inter
      have hCc' : (G.graph.neighborFinset u).filter (fun z => z ∉ C) =
          G.graph.neighborFinset u ∩ Cᶜ := by
        ext z
        simp
      rw [← hC', ← hCc', Nat.add_comm]
      exact (Finset.card_filter_add_card_filter_not
        (s := G.graph.neighborFinset u) (fun z => z ∈ C)).symm
    have hdA : ∀ a ∈ A, d a = dL a + C.card := by
      intro a ha
      have hinter : G.graph.neighborFinset a ∩ C = C := by
        apply Finset.Subset.antisymm Finset.inter_subset_right
        intro c hc
        rw [Finset.mem_inter]
        exact ⟨by
          simpa only [SimpleGraph.mem_neighborFinset] using hcomplete a ha c hc, hc⟩
      change d a = (G.graph.neighborFinset a ∩ Cᶜ).card + C.card
      rw [← G.degree_eq a, hsplit a, hinter]
    have hdB : ∀ b ∈ Cᶜ \ A, d b = dL b := by
      intro b hb
      have hinter : G.graph.neighborFinset b ∩ C = ∅ := by
        apply Finset.Subset.antisymm
        · intro c hc
          have hbc : G.graph.Adj b c := by
            simpa only [SimpleGraph.mem_neighborFinset] using (Finset.mem_inter.mp hc).1
          exact (hanticomplete b hb c (Finset.mem_inter.mp hc).2 hbc).elim
        · exact Finset.empty_subset _
      change d b = (G.graph.neighborFinset b ∩ Cᶜ).card
      rw [← G.degree_eq b, hsplit b, hinter, Finset.card_empty, Nat.add_zero]
    have hdC : ∀ c ∈ C, d c = dR c + A.card := by
      intro c hc
      have hinter : G.graph.neighborFinset c ∩ Cᶜ = A := by
        apply Finset.Subset.antisymm
        · intro x hx
          have hxCc := (Finset.mem_inter.mp hx).2
          by_contra hxA
          have hxB : x ∈ Cᶜ \ A := Finset.mem_sdiff.mpr ⟨hxCc, hxA⟩
          have hcx : G.graph.Adj c x := by
            simpa only [SimpleGraph.mem_neighborFinset] using (Finset.mem_inter.mp hx).1
          exact hanticomplete x hxB c hc hcx.symm
        · intro a ha
          rw [Finset.mem_inter]
          exact ⟨by
            simpa only [SimpleGraph.mem_neighborFinset] using (hcomplete a ha c hc).symm,
            hAC ha⟩
      change d c = (G.graph.neighborFinset c ∩ C).card + A.card
      calc
        d c = G.graph.degree c := (G.degree_eq c).symm
        _ = (G.graph.neighborFinset c ∩ Cᶜ).card +
            (G.graph.neighborFinset c ∩ C).card := hsplit c
        _ = A.card + (G.graph.neighborFinset c ∩ C).card := by rw [hinter]
        _ = (G.graph.neighborFinset c ∩ C).card + A.card := Nat.add_comm _ _
    let LG : SimpleGraph V := restrictGraph G.graph Cᶜ
    let RG : SimpleGraph V := restrictGraph G.graph C
    let hLdec : DecidableRel LG.Adj := inferInstance
    let hRdec : DecidableRel RG.Adj := inferInstance
    let L : PartRealization (Cᶜ : Finset V) dL :=
      { graph := LG
        adjDecidable := hLdec
        supported := by
          intro u w huw
          exact ⟨huw.2.1, huw.2.2⟩
        degree_eq := by
          letI : DecidableRel LG.Adj := hLdec
          intro u hu
          rw [← LG.card_neighborFinset_eq_degree,
            restrictGraph_neighborFinset G.graph Cᶜ u hu] }
    let R : PartRealization C dR :=
      { graph := RG
        adjDecidable := hRdec
        supported := by
          intro u w huw
          exact ⟨huw.2.1, huw.2.2⟩
        degree_eq := by
          letI : DecidableRel RG.Adj := hRdec
          intro u hu
          rw [← RG.card_neighborFinset_eq_degree,
            restrictGraph_neighborFinset G.graph C u hu] }
    refine ⟨A, C, dL, dR, hAC, hC, hCc, hdA, hdB, hdC, ?_, ⟨R⟩⟩
    refine ⟨L, ?_, ?_⟩
    · intro u hu v hv huv
      change (restrictGraph G.graph Cᶜ).Adj u v
      exact ⟨hAclique hu hv huv, hAC hu, hAC hv⟩
    · intro u hu v hv huv
      change (restrictGraph G.graph Cᶜ).Adj u v at huv
      exact hBindep u hu v hv huv.1

end Brualdi.RealizationGraph.Composition
