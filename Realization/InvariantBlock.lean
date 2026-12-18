import BrualdiLean.Sec5

namespace Brualdi.RealizationGraph.SBPlusOrd

open Brualdi.Ledger
open Brualdi.RealizationGraph
open Finset
open scoped BigOperators symmDiff

private def DirWalk {V : Type*} (R : V → V → Prop) (a b : V) (k : ℕ) : Prop :=
  ∃ v : ℕ → V, v 0 = a ∧ v k = b ∧ ∀ q, q < k → R (v q) (v (q + 1))

private theorem DirWalk.shortcut {V : Type*} {R : V → V → Prop} {a b : V} {k x y : ℕ}
    (v : ℕ → V) (hv0 : v 0 = a) (hvk : v k = b)
    (hedge : ∀ q, q < k → R (v q) (v (q + 1)))
    (hxy : x < y) (hyk : y ≤ k) (heq : v x = v y) :
    DirWalk R a b (k - (y - x)) := by
  have hdpos : 0 < y - x := by omega
  have hdk : y - x ≤ k := by omega
  let d := y - x
  let k' := k - d
  let w : ℕ → V := fun q => if q ≤ x then v q else v (q + d)
  refine ⟨w, ?_, ?_, ?_⟩
  · simp [w, hv0]
  · by_cases hkx : k' = x
    · have harg : k - (y - x) = x := by simpa [k', d] using hkx
      rw [harg]
      simp only [w, le_refl, ↓reduceIte]
      have hyk' : y = k := by omega
      rw [heq, hyk', hvk]
    · have hxk' : x < k' := by omega
      have hnot : ¬ k - (y - x) ≤ x := by simpa [k', d] using Nat.not_le.mpr hxk'
      simp only [w, hnot, ↓reduceIte]
      have hsum : k' + d = k := by omega
      have hsum' : k - (y - x) + d = k := by simpa [k', d] using hsum
      rw [hsum', hvk]
  · intro q hq
    by_cases hqx : q < x
    · have hq1x : q + 1 ≤ x := by omega
      simp only [w, Nat.le_of_lt hqx, hq1x, ↓reduceIte]
      exact hedge q (by omega)
    · have hxq : x ≤ q := by omega
      by_cases hqx' : q = x
      · subst q
        have hxk' : x < k' := hq
        have hyklt : y < k := by omega
        simp only [w, le_refl, ↓reduceIte, Nat.not_le.mpr (by omega : x < x + 1), d]
        have harg : x + 1 + (y - x) = y + 1 := by omega
        rw [harg]
        rw [heq]
        exact hedge y hyklt
      · have hxq' : x < q := lt_of_le_of_ne hxq (Ne.symm hqx')
        have hq1 : x < q + 1 := by omega
        simp only [w, Nat.not_le.mpr hxq', Nat.not_le.mpr hq1, ↓reduceIte]
        simpa [Nat.add_assoc, Nat.add_comm d 1] using hedge (q + d) (by omega)

private theorem DirWalk.rerouteTwo {V : Type*} {S : V → V → Prop} {a b : V} {k : ℕ}
    (v : ℕ → V) (hv0 : v 0 = a) (hvk : v k = b) (hk : 3 ≤ k)
    (hfirst : S (v 0) (v 3))
    (hsuffix : ∀ q, 3 ≤ q → q < k → S (v q) (v (q + 1))) :
    DirWalk S a b (k - 2) := by
  let w : ℕ → V := fun q => if q = 0 then v 0 else v (q + 2)
  refine ⟨w, by simp [w, hv0], ?_, ?_⟩
  · have hkpos : k - 2 ≠ 0 := by omega
    simp only [w, hkpos, ↓reduceIte]
    have harg : k - 2 + 2 = k := by omega
    rw [harg, hvk]
  · intro q hq
    by_cases hq0 : q = 0
    · subst q
      simpa [w] using hfirst
    · simp only [w, hq0, ↓reduceIte]
      have hq10 : q + 1 ≠ 0 := by omega
      simp only [hq10, ↓reduceIte]
      simpa [Nat.add_assoc, Nat.add_comm 1 2] using
        hsuffix (q + 2) (by omega) (by omega)

private def matrixArc {m n : ℕ} (M : Brualdi.ZeroOneMat m n) :
    (Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → Prop
  | .inl i, .inr j => M i j = false
  | .inr j, .inl i => M i j = true
  | _, _ => False

private def DirReach {V : Type*} (R : V → V → Prop) (a b : V) : Prop :=
  ∃ k, DirWalk R a b k

private theorem switchMat_eq_of_not_block {m n : ℕ} {M : Brualdi.ZeroOneMat m n}
    {i i' : Fin m} {j j' : Fin n} {a : Fin m} {b : Fin n}
    (h : ¬ ((a = i ∨ a = i') ∧ (b = j ∨ b = j'))) :
    Brualdi.Ryser.switchMat M i i' j j' a b = M a b := by
  simp only [Brualdi.Ryser.switchMat]
  split_ifs with h1 h2 h3 h4
  · exact (h ⟨Or.inl h1.1, Or.inl h1.2⟩).elim
  · exact (h ⟨Or.inr h2.1, Or.inr h2.2⟩).elim
  · exact (h ⟨Or.inl h3.1, Or.inr h3.2⟩).elim
  · exact (h ⟨Or.inr h4.1, Or.inl h4.2⟩).elim
  · rfl

private theorem noReturn_false {m n : ℕ} {r : Fin m → ℕ} {s : Fin n → ℕ}
    (i₀ : Fin m) (j₀ : Fin n)
    (hfixed : ∀ N : MarginClass r s, N.val i₀ j₀ = false)
    (M : MarginClass r s) :
    ¬ DirReach (matrixArc M.val) (.inr j₀) (.inl i₀) := by
  classical
  rintro ⟨kM, hkM⟩
  let Bad : ℕ → Prop := fun k =>
    ∃ N : MarginClass r s, DirWalk (matrixArc N.val) (.inr j₀) (.inl i₀) k
  have hBad : ∃ k, Bad k := ⟨kM, M, hkM⟩
  let k := Nat.find hBad
  obtain ⟨N, v, hv0, hvk, hedge⟩ := Nat.find_spec hBad
  change v k = .inl i₀ at hvk
  change ∀ q, q < k → matrixArc N.val (v q) (v (q + 1)) at hedge
  have hsimple : ∀ {x y : ℕ}, x < y → y ≤ k → v x ≠ v y := by
    intro x y hxy hyk heq
    have hshort := DirWalk.shortcut v hv0 hvk hedge hxy hyk heq
    have hlt : k - (y - x) < k := by omega
    exact Nat.find_min hBad hlt ⟨N, hshort⟩
  have hkpos : 0 < k := by
    by_contra hk
    have hk0 : k = 0 := by omega
    rw [hk0] at hvk
    rw [hv0] at hvk
    simp at hvk
  have he0 := hedge 0 hkpos
  obtain ⟨a₁, hv1, ha₁j₀⟩ :
      ∃ a₁ : Fin m, v 1 = .inl a₁ ∧ N.val a₁ j₀ = true := by
    cases h1 : v 1 with
    | inl a =>
        refine ⟨a, ?_, ?_⟩
        · rfl
        simpa [matrixArc, hv0, h1] using he0
    | inr b =>
        simp [matrixArc, hv0, h1] at he0
  have hk1 : k ≠ 1 := by
    intro hk
    have hv1end : v 1 = .inl i₀ := by rw [← hk]; exact hvk
    have ha : a₁ = i₀ := Sum.inl_injective (hv1.symm.trans hv1end)
    subst a₁
    rw [hfixed N] at ha₁j₀
    contradiction
  have hk2 : 2 ≤ k := by omega
  have he1 := hedge 1 (by omega)
  obtain ⟨b₁, hv2, ha₁b₁⟩ :
      ∃ b₁ : Fin n, v 2 = .inr b₁ ∧ N.val a₁ b₁ = false := by
    cases h2 : v 2 with
    | inl a =>
        simp [matrixArc, hv1, h2] at he1
    | inr b =>
        refine ⟨b, ?_, ?_⟩
        · rfl
        simpa [matrixArc, hv1, h2] using he1
  by_cases hcross : N.val i₀ b₁ = true
  · have hi : i₀ ≠ a₁ := by
      intro h
      subst a₁
      rw [hfixed N] at ha₁j₀
      contradiction
    have hj : b₁ ≠ j₀ := by
      intro h
      subst b₁
      rw [ha₁j₀] at ha₁b₁
      contradiction
    have hb : Brualdi.Ryser.SwitchBlock N.val i₀ a₁ b₁ j₀ :=
      ⟨hi, hj, hcross, ha₁j₀, hfixed N, ha₁b₁⟩
    let N' : MarginClass r s :=
      ⟨Brualdi.Ryser.switchMat N.val i₀ a₁ b₁ j₀,
        Brualdi.Ryser.interchange_preserves_margins
          (Brualdi.Ryser.switch_interchange hb) N.property⟩
    have hchanged : N'.val i₀ j₀ = true := by
      simp [N', Brualdi.Ryser.switchMat, hi, hj.symm]
    rw [hfixed N'] at hchanged
    contradiction
  · have hcross0 : N.val i₀ b₁ = false := by simpa using hcross
    have hk2ne : k ≠ 2 := by
      intro hk
      have hv2end : v 2 = .inl i₀ := by rw [← hk]; exact hvk
      rw [hv2] at hv2end
      simp at hv2end
    have hk3 : 3 ≤ k := by omega
    have he2 := hedge 2 (by omega)
    obtain ⟨a₂, hv3, ha₂b₁⟩ :
        ∃ a₂ : Fin m, v 3 = .inl a₂ ∧ N.val a₂ b₁ = true := by
      cases h3 : v 3 with
      | inl a =>
          refine ⟨a, ?_, ?_⟩
          · rfl
          simpa [matrixArc, hv2, h3] using he2
      | inr b =>
          simp [matrixArc, hv2, h3] at he2
    have ha₂j₀ : N.val a₂ j₀ = false := by
      by_contra h
      have ht : N.val a₂ j₀ = true := by simpa using h
      have hfirst : matrixArc N.val (v 0) (v 3) := by
        simpa [matrixArc, hv0, hv3] using ht
      have hshort := DirWalk.rerouteTwo v hv0 hvk hk3 hfirst
        (fun q _ hq => hedge q hq)
      exact Nat.find_min hBad (by omega : k - 2 < k) ⟨N, hshort⟩
    have ha : a₁ ≠ a₂ := by
      intro h
      subst a₂
      rw [ha₁b₁] at ha₂b₁
      contradiction
    have hj : j₀ ≠ b₁ := by
      intro h
      subst b₁
      rw [ha₁j₀] at ha₁b₁
      contradiction
    have hb : Brualdi.Ryser.SwitchBlock N.val a₁ a₂ j₀ b₁ :=
      ⟨ha, hj, ha₁j₀, ha₂b₁, ha₁b₁, ha₂j₀⟩
    let N' : MarginClass r s :=
      ⟨Brualdi.Ryser.switchMat N.val a₁ a₂ j₀ b₁,
        Brualdi.Ryser.interchange_preserves_margins
          (Brualdi.Ryser.switch_interchange hb) N.property⟩
    have hfirst : matrixArc N'.val (v 0) (v 3) := by
      have hnew : N'.val a₂ j₀ = true := by
        simp [N', Brualdi.Ryser.switchMat, ha.symm, hj]
      simpa [matrixArc, hv0, hv3] using hnew
    have hsuffix : ∀ q, 3 ≤ q → q < k →
        matrixArc N'.val (v q) (v (q + 1)) := by
      intro q hq3 hqk
      have hold := hedge q hqk
      cases hx : v q with
      | inl a =>
          cases hy : v (q + 1) with
          | inl a' => simp [matrixArc, hx, hy] at hold
          | inr b =>
              have hout : N'.val a b = N.val a b := by
                apply switchMat_eq_of_not_block
                rintro ⟨(hai | hai), (hbj | hbj)⟩
                · have : v q = v 1 := by simp [hx, hv1, hai]
                  exact hsimple (x := 1) (y := q) (by omega) (by omega) this.symm
                · have : v q = v 1 := by simp [hx, hv1, hai]
                  exact hsimple (x := 1) (y := q) (by omega) (by omega) this.symm
                · subst a
                  have : v (q + 1) = v 0 := by simp [hy, hv0, hbj]
                  exact hsimple (x := 0) (y := q + 1) (by omega) (by omega) this.symm
                · subst a
                  have : v (q + 1) = v 2 := by simp [hy, hv2, hbj]
                  exact hsimple (x := 2) (y := q + 1) (by omega) (by omega) this.symm
              simpa [matrixArc, hx, hy, hout] using hold
      | inr b =>
          cases hy : v (q + 1) with
          | inl a =>
              have hout : N'.val a b = N.val a b := by
                apply switchMat_eq_of_not_block
                rintro ⟨(hai | hai), (hbj | hbj)⟩
                · subst a
                  have : v q = v 0 := by simp [hx, hv0, hbj]
                  exact hsimple (x := 0) (y := q) (by omega) (by omega) this.symm
                · subst a
                  have : v q = v 2 := by simp [hx, hv2, hbj]
                  exact hsimple (x := 2) (y := q) (by omega) (by omega) this.symm
                · subst a
                  have : v q = v 0 := by simp [hx, hv0, hbj]
                  exact hsimple (x := 0) (y := q) (by omega) (by omega) this.symm
                · subst a
                  have : v q = v 2 := by simp [hx, hv2, hbj]
                  exact hsimple (x := 2) (y := q) (by omega) (by omega) this.symm
              simpa [matrixArc, hx, hy, hout] using hold
          | inr b' => simp [matrixArc, hx, hy] at hold
    have hshort := DirWalk.rerouteTwo v hv0 hvk hk3 hfirst hsuffix
    exact Nat.find_min hBad (by omega : k - 2 < k) ⟨N', hshort⟩

private theorem DirWalk.reverse_of {V : Type*} {R S : V → V → Prop} {a b : V} {k : ℕ}
    (hrev : ∀ {x y}, R x y → S y x) (h : DirWalk R a b k) :
    DirWalk S b a k := by
  obtain ⟨v, hv0, hvk, hedge⟩ := h
  let w : ℕ → V := fun q => v (k - q)
  refine ⟨w, by simpa [w] using hvk, by simpa [w] using hv0, ?_⟩
  intro q hq
  have hi : k - (q + 1) < k := by omega
  have harg : k - (q + 1) + 1 = k - q := by omega
  have he := hedge (k - (q + 1)) hi
  rw [harg] at he
  simpa [w] using hrev he

private def complementMat {m n : ℕ} (M : ZeroOneMat m n) : ZeroOneMat m n :=
  fun i j => !M i j

private theorem rowSum_complementMat {m n : ℕ} (M : ZeroOneMat m n) (i : Fin m) :
    rowSum (complementMat M) i + rowSum M i = n := by
  change (∑ j : Fin n, if !M i j then 1 else 0) +
    (∑ j : Fin n, if M i j then 1 else 0) = n
  rw [← Finset.sum_add_distrib]
  calc
    (∑ j : Fin n, ((if !M i j then 1 else 0) + (if M i j then 1 else 0))) =
        ∑ _j : Fin n, 1 := by
          apply Finset.sum_congr rfl
          intro j _
          cases M i j <;> rfl
    _ = n := by simp

private theorem colSum_complementMat {m n : ℕ} (M : ZeroOneMat m n) (j : Fin n) :
    colSum (complementMat M) j + colSum M j = m := by
  change (∑ i : Fin m, if !M i j then 1 else 0) +
    (∑ i : Fin m, if M i j then 1 else 0) = m
  rw [← Finset.sum_add_distrib]
  calc
    (∑ i : Fin m, ((if !M i j then 1 else 0) + (if M i j then 1 else 0))) =
        ∑ _i : Fin m, 1 := by
          apply Finset.sum_congr rfl
          intro i _
          cases M i j <;> rfl
    _ = m := by simp

private theorem matrixArc_complement_reverse {m n : ℕ} {M : ZeroOneMat m n}
    {x y : Fin m ⊕ Fin n} (h : matrixArc M x y) :
    matrixArc (complementMat M) y x := by
  cases x <;> cases y <;> simp_all [matrixArc, complementMat]

private theorem noReturn_true {m n : ℕ} {r : Fin m → ℕ} {s : Fin n → ℕ}
    (i₀ : Fin m) (j₀ : Fin n)
    (hfixed : ∀ N : MarginClass r s, N.val i₀ j₀ = true)
    (M : MarginClass r s) :
    ¬ DirReach (matrixArc M.val) (.inl i₀) (.inr j₀) := by
  classical
  let r' : Fin m → ℕ := fun i => n - r i
  let s' : Fin n → ℕ := fun j => m - s j
  have hrle : ∀ i, r i ≤ n := by
    intro i
    have hc := rowSum_complementMat M.val i
    rw [M.property.1 i] at hc
    omega
  have hsle : ∀ j, s j ≤ m := by
    intro j
    have hc := colSum_complementMat M.val j
    rw [M.property.2 j] at hc
    omega
  let comp : MarginClass r s → MarginClass r' s' := fun N =>
    ⟨complementMat N.val, by
      constructor
      · intro i
        have hc := rowSum_complementMat N.val i
        rw [N.property.1 i] at hc
        simp only [r']
        omega
      · intro j
        have hc := colSum_complementMat N.val j
        rw [N.property.2 j] at hc
        simp only [s']
        omega⟩
  let uncomp : MarginClass r' s' → MarginClass r s := fun K =>
    ⟨complementMat K.val, by
      constructor
      · intro i
        have hc := rowSum_complementMat K.val i
        rw [K.property.1 i] at hc
        simp only [r'] at hc
        have := hrle i
        omega
      · intro j
        have hc := colSum_complementMat K.val j
        rw [K.property.2 j] at hc
        simp only [s'] at hc
        have := hsle j
        omega⟩
  have hfixed' : ∀ K : MarginClass r' s', K.val i₀ j₀ = false := by
    intro K
    have hk := hfixed (uncomp K)
    change (!K.val i₀ j₀) = true at hk
    cases hcell : K.val i₀ j₀ <;> simp_all
  have hno := noReturn_false i₀ j₀ hfixed' (comp M)
  rintro ⟨k, hk⟩
  apply hno
  refine ⟨k, DirWalk.reverse_of (S := matrixArc (comp M).val) ?_ hk⟩
  intro x y hxy
  exact matrixArc_complement_reverse hxy

private theorem DirReach.refl {V : Type*} {R : V → V → Prop} (a : V) :
    DirReach R a a := by
  refine ⟨0, fun _ => a, rfl, rfl, ?_⟩
  intro q hq
  omega

private theorem DirReach.tail {V : Type*} {R : V → V → Prop} {a b c : V}
    (hab : DirReach R a b) (hbc : R b c) : DirReach R a c := by
  obtain ⟨k, v, hv0, hvk, hedge⟩ := hab
  let w : ℕ → V := fun q => if q ≤ k then v q else c
  refine ⟨k + 1, w, by simp [w, hv0], ?_, ?_⟩
  · simp [w]
  · intro q hq
    by_cases hqk : q < k
    · have hq1 : q + 1 ≤ k := by omega
      simp only [w, Nat.le_of_lt hqk, hq1, ↓reduceIte]
      exact hedge q hqk
    · have hqeq : q = k := by omega
      subst q
      simp [w, hvk, hbc]

private def oneCount {m n : ℕ} (M : ZeroOneMat m n)
    (A : Finset (Fin m)) (B : Finset (Fin n)) : ℕ :=
  ∑ i ∈ A, ∑ j ∈ B, if M i j then 1 else 0

private theorem oneCount_eq_filter_card {m n : ℕ} (M : ZeroOneMat m n)
    (A : Finset (Fin m)) (B : Finset (Fin n)) :
    oneCount M A B = ((A ×ˢ B).filter fun p => M p.1 p.2 = true).card := by
  unfold oneCount
  calc
    (∑ i ∈ A, ∑ j ∈ B, if M i j = true then 1 else 0) =
        ∑ p ∈ A ×ˢ B, if M p.1 p.2 = true then 1 else 0 :=
          (Finset.sum_product A B (fun p => if M p.1 p.2 = true then 1 else 0)).symm
    _ = ((A ×ˢ B).filter fun p => M p.1 p.2 = true).card := by
      simpa using
        (Finset.sum_boole (R := ℕ) (fun p : Fin m × Fin n => M p.1 p.2 = true) (A ×ˢ B))

private theorem oneCount_le {m n : ℕ} (M : ZeroOneMat m n)
    (A : Finset (Fin m)) (B : Finset (Fin n)) :
    oneCount M A B ≤ A.card * B.card := by
  rw [oneCount_eq_filter_card, ← Finset.card_product]
  exact Finset.card_le_card (Finset.filter_subset _ _)

private theorem oneCount_eq_full {m n : ℕ} {M : ZeroOneMat m n}
    {A : Finset (Fin m)} {B : Finset (Fin n)}
    (h : ∀ i ∈ A, ∀ j ∈ B, M i j = true) :
    oneCount M A B = A.card * B.card := by
  unfold oneCount
  calc
    (∑ i ∈ A, ∑ j ∈ B, if M i j then 1 else 0) =
        ∑ i ∈ A, B.card := by
          apply Finset.sum_congr rfl
          intro i hi
          calc
            (∑ j ∈ B, if M i j then 1 else 0) = ∑ _j ∈ B, 1 := by
              apply Finset.sum_congr rfl
              intro j hj
              simp [h i hi j hj]
            _ = B.card := by simp
    _ = A.card * B.card := by simp

private theorem oneCount_eq_zero {m n : ℕ} {M : ZeroOneMat m n}
    {A : Finset (Fin m)} {B : Finset (Fin n)}
    (h : ∀ i ∈ A, ∀ j ∈ B, M i j = false) :
    oneCount M A B = 0 := by
  unfold oneCount
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  simp [h i hi j hj]

private theorem cell_true_of_oneCount_eq_full {m n : ℕ} {M : ZeroOneMat m n}
    {A : Finset (Fin m)} {B : Finset (Fin n)}
    (hcount : oneCount M A B = A.card * B.card)
    {i : Fin m} (hi : i ∈ A) {j : Fin n} (hj : j ∈ B) : M i j = true := by
  have hcard : ((A ×ˢ B).filter fun p => M p.1 p.2 = true).card = (A ×ˢ B).card := by
    rw [← oneCount_eq_filter_card, hcount, Finset.card_product]
  have heq : ((A ×ˢ B).filter fun p => M p.1 p.2 = true) = A ×ˢ B :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have hp : (i, j) ∈ A ×ˢ B := by simp [hi, hj]
  rw [← heq] at hp
  simpa using (Finset.mem_filter.mp hp).2

private theorem cell_false_of_oneCount_eq_zero {m n : ℕ} {M : ZeroOneMat m n}
    {A : Finset (Fin m)} {B : Finset (Fin n)}
    (hcount : oneCount M A B = 0)
    {i : Fin m} (hi : i ∈ A) {j : Fin n} (hj : j ∈ B) : M i j = false := by
  have hcard : ((A ×ˢ B).filter fun p => M p.1 p.2 = true).card = 0 := by
    rw [← oneCount_eq_filter_card, hcount]
  have hempty : ((A ×ˢ B).filter fun p => M p.1 p.2 = true) = ∅ :=
    Finset.card_eq_zero.mp hcard
  cases hcell : M i j with
  | false => rfl
  | true =>
      have hp : (i, j) ∈ ((A ×ˢ B).filter fun p => M p.1 p.2 = true) := by
        simp [hi, hj, hcell]
      rw [hempty] at hp
      simp at hp

private theorem oneCount_add_compl_right {m n : ℕ} (M : ZeroOneMat m n)
    (A : Finset (Fin m)) (B : Finset (Fin n)) :
    oneCount M A B + oneCount M A Bᶜ = ∑ i ∈ A, rowSum M i := by
  unfold oneCount rowSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_add_sum_compl B (fun j => if M i j then 1 else 0)

private theorem oneCount_add_compl_left {m n : ℕ} (M : ZeroOneMat m n)
    (A : Finset (Fin m)) (B : Finset (Fin n)) :
    oneCount M A B + oneCount M Aᶜ B = ∑ j ∈ B, colSum M j := by
  unfold oneCount colSum
  calc
    (∑ i ∈ A, ∑ j ∈ B, if M i j then 1 else 0) +
        (∑ i ∈ Aᶜ, ∑ j ∈ B, if M i j then 1 else 0) =
        (∑ j ∈ B, ∑ i ∈ A, if M i j then 1 else 0) +
          (∑ j ∈ B, ∑ i ∈ Aᶜ, if M i j then 1 else 0) := by
            congr 1 <;> exact Finset.sum_comm
    _ = ∑ j ∈ B, ((∑ i ∈ A, if M i j then 1 else 0) +
        ∑ i ∈ Aᶜ, if M i j then 1 else 0) := by
          rw [Finset.sum_add_distrib]
    _ = ∑ j ∈ B, ∑ i, if M i j then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          exact Finset.sum_add_sum_compl A (fun i => if M i j then 1 else 0)

private theorem cut_count_balance {m n : ℕ} {r : Fin m → ℕ} {s : Fin n → ℕ}
    (M N : MarginClass r s) (P : Finset (Fin m)) (Q : Finset (Fin n)) :
    oneCount M.val P Q + oneCount N.val Pᶜ Qᶜ =
      oneCount N.val P Q + oneCount M.val Pᶜ Qᶜ := by
  have hMr := oneCount_add_compl_right M.val P Q
  have hNr := oneCount_add_compl_right N.val P Q
  have hMc := oneCount_add_compl_left M.val P Qᶜ
  have hNc := oneCount_add_compl_left N.val P Qᶜ
  have hr : (∑ i ∈ P, rowSum M.val i) = ∑ i ∈ P, rowSum N.val i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [M.property.1 i, N.property.1 i]
  have hc : (∑ j ∈ Qᶜ, colSum M.val j) = ∑ j ∈ Qᶜ, colSum N.val j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [M.property.2 j, N.property.2 j]
  omega

private theorem transport_forced_blocks {m n : ℕ} {r : Fin m → ℕ} {s : Fin n → ℕ}
    (M : MarginClass r s) (P : Finset (Fin m)) (Q : Finset (Fin n))
    (hones : ∀ i ∈ P, ∀ j ∈ Q, M.val i j = true)
    (hzeros : ∀ i ∉ P, ∀ j ∉ Q, M.val i j = false) :
    ∀ N : MarginClass r s,
      (∀ i ∈ P, ∀ j ∈ Q, N.val i j = true) ∧
      (∀ i ∉ P, ∀ j ∉ Q, N.val i j = false) := by
  intro N
  have hMone : oneCount M.val P Q = P.card * Q.card := oneCount_eq_full hones
  have hMzero : oneCount M.val Pᶜ Qᶜ = 0 := by
    apply oneCount_eq_zero
    intro i hi j hj
    exact hzeros i (by simpa using hi) j (by simpa using hj)
  have hbalance := cut_count_balance M N P Q
  have hNle := oneCount_le N.val P Q
  have hNone : oneCount N.val P Q = P.card * Q.card := by omega
  have hNzero : oneCount N.val Pᶜ Qᶜ = 0 := by omega
  constructor
  · intro i hi j hj
    exact cell_true_of_oneCount_eq_full hNone hi hj
  · intro i hi j hj
    exact cell_false_of_oneCount_eq_zero hNzero (by simpa using hi) (by simpa using hj)

private noncomputable def reachableVertices {m n : ℕ} (M : ZeroOneMat m n)
    (h : Fin m ⊕ Fin n) : Finset (Fin m ⊕ Fin n) := by
  classical
  exact Finset.univ.filter fun x => DirReach (matrixArc M) h x

private noncomputable def reachableRows {m n : ℕ} (M : ZeroOneMat m n)
    (h : Fin m ⊕ Fin n) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i => Sum.inl i ∈ reachableVertices M h

private noncomputable def nonreachableCols {m n : ℕ} (M : ZeroOneMat m n)
    (h : Fin m ⊕ Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j => Sum.inr j ∉ reachableVertices M h

private theorem reachable_cut_blocks {m n : ℕ} (M : ZeroOneMat m n)
    (h : Fin m ⊕ Fin n) :
    (∀ i ∈ reachableRows M h, ∀ j ∈ nonreachableCols M h, M i j = true) ∧
    (∀ i ∉ reachableRows M h, ∀ j ∉ nonreachableCols M h, M i j = false) := by
  classical
  constructor
  · intro i hi j hj
    have hir : DirReach (matrixArc M) h (.inl i) := by
      simpa [reachableRows, reachableVertices] using hi
    have hjr : ¬ DirReach (matrixArc M) h (.inr j) := by
      simpa [nonreachableCols, reachableVertices] using hj
    by_cases hcell : M i j = true
    · exact hcell
    · have hcell0 : M i j = false := by simpa using hcell
      exact (hjr (DirReach.tail hir (by simpa [matrixArc] using hcell0))).elim
  · intro i hi j hj
    have hir : ¬ DirReach (matrixArc M) h (.inl i) := by
      intro hir
      exact hi (by simpa [reachableRows, reachableVertices] using hir)
    have hjr : DirReach (matrixArc M) h (.inr j) := by
      by_contra hjr
      exact hj (by simpa [nonreachableCols, reachableVertices] using hjr)
    by_cases hcell : M i j = false
    · exact hcell
    · have hcell1 : M i j = true := by simpa using hcell
      exact (hir (DirReach.tail hjr (by simpa [matrixArc] using hcell1))).elim

/-- An invariant cell forces complementary all-one and all-zero rectangles. -/
theorem invariantPosition_forces_block_proved {m n : ℕ} (r : Fin m → ℕ) (s : Fin n → ℕ)
    (hne : Nonempty (MarginClass r s))
    (i₀ : Fin m) (j₀ : Fin n) (hinv : ¬ CellVaries r s i₀ j₀) :
    ∃ P : Finset (Fin m), ∃ Q : Finset (Fin n),
      ((P.Nonempty ∧ Q.Nonempty) ∨ (Pᶜ.Nonempty ∧ Qᶜ.Nonempty)) ∧
      ∀ M : MarginClass r s,
        (∀ i ∈ P, ∀ j ∈ Q, M.val i j = true) ∧
        (∀ i ∉ P, ∀ j ∉ Q, M.val i j = false) := by
  classical
  let M₀ : MarginClass r s := Classical.choice hne
  have hfixed : ∀ N : MarginClass r s, N.val i₀ j₀ = M₀.val i₀ j₀ := by
    intro N
    by_contra hneCell
    exact hinv ⟨M₀, N, fun h => hneCell h.symm⟩
  cases hcell : M₀.val i₀ j₀ with
  | false =>
      let h : Fin m ⊕ Fin n := .inr j₀
      let P := reachableRows M₀.val h
      let Q := nonreachableCols M₀.val h
      have hfixed0 : ∀ N : MarginClass r s, N.val i₀ j₀ = false := by
        intro N
        exact (hfixed N).trans hcell
      have hno : ¬ DirReach (matrixArc M₀.val) h (.inl i₀) := by
        simpa [h] using noReturn_false i₀ j₀ hfixed0 M₀
      have hhead : DirReach (matrixArc M₀.val) h (.inr j₀) := by
        simpa [h] using DirReach.refl (R := matrixArc M₀.val) h
      have hnonempty : (Pᶜ.Nonempty ∧ Qᶜ.Nonempty) := by
        constructor
        · refine ⟨i₀, ?_⟩
          simp [P, reachableRows, reachableVertices, hno]
        · refine ⟨j₀, ?_⟩
          simp [Q, nonreachableCols, reachableVertices, hhead]
      obtain ⟨hones, hzeros⟩ := reachable_cut_blocks M₀.val h
      exact ⟨P, Q, Or.inr hnonempty,
        transport_forced_blocks M₀ P Q hones hzeros⟩
  | true =>
      let h : Fin m ⊕ Fin n := .inl i₀
      let P := reachableRows M₀.val h
      let Q := nonreachableCols M₀.val h
      have hfixed1 : ∀ N : MarginClass r s, N.val i₀ j₀ = true := by
        intro N
        exact (hfixed N).trans hcell
      have hno : ¬ DirReach (matrixArc M₀.val) h (.inr j₀) := by
        simpa [h] using noReturn_true i₀ j₀ hfixed1 M₀
      have hhead : DirReach (matrixArc M₀.val) h (.inl i₀) := by
        simpa [h] using DirReach.refl (R := matrixArc M₀.val) h
      have hnonempty : (P.Nonempty ∧ Q.Nonempty) := by
        constructor
        · refine ⟨i₀, ?_⟩
          simp [P, reachableRows, reachableVertices, hhead]
        · refine ⟨j₀, ?_⟩
          simp [Q, nonreachableCols, reachableVertices, hno]
      obtain ⟨hones, hzeros⟩ := reachable_cut_blocks M₀.val h
      exact ⟨P, Q, Or.inl hnonempty,
        transport_forced_blocks M₀ P Q hones hzeros⟩

end Brualdi.RealizationGraph.SBPlusOrd
