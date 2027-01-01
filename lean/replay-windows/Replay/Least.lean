module
public import Replay.Induction

@[expose] public section

/-! Decode a number from its set of candidate positions. The least true
position of a represented nonempty set is a named time. All longer prefix
tests stabilize there, even for nonstandard positions. -/
set_option autoImplicit false
open Filter
namespace Replay.Product.Family
open Lower Upper
noncomputable section
variable {d n : ℕ} {G : Family d} {I : G.Tick → Prop}

theorem root_zero (G : Family d) (i j : ℕ) :
    readBit (G.word root i) j = false := by
  simp [readBit,word,root,eval,op,zero]

/-- Find the first discrepancy from the silent word. Any given member of
the set bounds it from above, so the candidate is inside the cut. -/
theorem first_of_nonempty (h : Rich G) (hc : G.Cut I) (v : Domain I)
    (e : ∃ t, v.val t = true) : ∃ j, First v j := by
  obtain ⟨w,rfl⟩ := embed_onto I v
  let j := stamp G.num (.app 9 [w,root])
  have hj : ∀ᶠ i in U, coord j i = firstDiff (G.word w i) (G.word root i) :=
    (coord_stamp G.num _).mono fun _ e => e.trans (h.diff _ _ _)
  have low (t : Subtype I) (ht : (embed I w).val t = true) :
      j ≤ t.val ∧ G.digit w j = true := by
    have hf : ∀ᶠ i in U, coord j i ≤ coord t.val i ∧ G.digit w j = true := by
      apply (hj.and ((G.digit_eq w t.val).and (G.digit_eq w j))).mono
      rintro i ⟨he,hw,hd⟩
      have hn : readBit (G.word w i) (coord t.val i) ≠ readBit (G.word root i) (coord t.val i) := by
        rw [hw,root_zero]
        exact ne_of_eq_of_ne ht (by decide)
      obtain ⟨le,ne⟩ := firstDiff_spec hn
      rw [← he] at le ne
      rw [hd,root_zero] at ne
      exact ⟨le,Bool.eq_true_of_not_eq_false ne⟩
    obtain ⟨_,_,hm⟩ := hf.exists
    exact ⟨loc_le.mpr (hf.mono fun _ e => e.1),hm⟩
  obtain ⟨t,ht⟩ := e
  obtain ⟨le,hm⟩ := low t ht
  refine ⟨⟨j,hc.2.2.1 _ _ t.property le⟩,hm,fun u hu => ?_⟩
  exact Bool.eq_false_iff.mpr fun e => not_le_of_gt hu (low u e).1

def decode (h : Rich G) (hc : G.Cut I) (w : Domain I) : Subtype I := by
  classical
  exact if e : ∃ t, w.val t = true then (first_of_nonempty h hc w e).choose else beginning hc

theorem first_decode (h : Rich G) (hc : G.Cut I) {w : Domain I}
    (e : ∃ j, w.val j = true) : First w (decode h hc w) := by
  rw [decode,dite_eq_left e]
  exact (first_of_nonempty h hc w e).choose_spec

theorem decode_first (h : Rich G) (hc : G.Cut I) {w : Domain I} {j : Subtype I}
    (e : First w j) : decode h hc w = j :=
  (first_decode h hc ⟨j,e.1⟩).unique e

theorem decode_empty (h : Rich G) (hc : G.Cut I) {w : Domain I}
    (e : ¬∃ j, w.val j = true) : decode h hc w = beginning hc := by
  rw [decode,dite_eq_right e]

theorem decode_ask (h : Rich G) (hc : G.Cut I) (x : Subtype I) :
    decode h hc (ask x) = x :=
  decode_first h hc ⟨(ask_spec h hc _ _).mpr rfl,fun _ hj =>
    Bool.eq_false_iff.mpr fun e => ne_of_lt hj ((ask_spec h hc _ _).mp e)⟩

theorem decode_surjective (h : Rich G) (hc : G.Cut I) :
    Function.Surjective (decode h hc) := fun x => ⟨ask x,decode_ask h hc x⟩

theorem announce_iff (h : Rich G) (hc : G.Cut I) (ψ : Subtype I → Prop) (x y : Domain I) :
    Announce (nextTime h hc) ψ x y ↔
      ((∃ j, y.val j = true) →
        (x.val (nextTime h hc (decode h hc y)) = true ↔ ψ (decode h hc y))) := by
  refine ⟨fun ha he => ha _ (first_decode h hc he),fun he j hj => ?_⟩
  simpa only [decode_first h hc hj] using he ⟨j,hj.1⟩

/-- Finite decoding uses only the bits supplied. Empty words and all-zero
words both represent zero. -/
def decodeWord (w : Word n) : ℕ := by
  classical
  exact if e : ∃ j : ℕ, readBit w j = true then Nat.find e else 0

theorem decodeWord_first (w : Word n) (j : Fin n) (hj : w j = true)
    (he : ∀ k : Fin n, k.val < j.val → w k = false) :
    decodeWord w = j.val := by
  classical
  have h : readBit w j.val = true := by simp [readBit,j.isLt,hj]
  have e : ∃ k, readBit w k = true := ⟨_,h⟩
  rw [decodeWord,dite_eq_left e]
  apply le_antisymm (Nat.find_min' e h)
  by_contra hn
  have hl := Nat.lt_of_not_ge hn
  have hk := lt_trans hl j.isLt
  have hs := Nat.find_spec e
  rw [readBit,dite_eq_left hk, he _ hl] at hs
  contradiction

theorem decodeWord_empty (w : Word n) (e : ¬∃ j, w j = true) :
    decodeWord w = 0 := by
  have h : ¬∃ j : ℕ, readBit w j = true := by
    rintro ⟨j,hj⟩
    unfold readBit at hj
    split at hj
    · exact e ⟨_,hj⟩
    · contradiction
  rw [decodeWord,dite_eq_right h]

/-- One common threshold works for the occupancy and least-position tests.
The named discrepancy lemma compares whole prefixes, including nonstandard
indices which cannot be reached by external induction. -/
theorem decode_and_has_stable (h : Rich G) (hc : G.Cut I) (w : Name) :
    ∃ b : Subtype I, ∀ t : Subtype I, b ≤ t →
      ∀ᶠ i in U, ∀ hi : coord t.val i < G.size i,
        let y := trunc (G.word w i) (coord t.val i+1) hi
        decodeWord y = coord (decode h hc (embed I w)).val i ∧
          ((∃ j, y j = true) ↔ ∃ j, (embed I w).val j = true) := by
  classical
  by_cases e : ∃ j, (embed I w).val j = true
  · let b := decode h hc (embed I w)
    have hf : First (embed I w) b := first_decode h hc e
    have before := agree_prefix h.toClosed hc w root true b (by
      intro u hu
      have lt : u < b := by simpa [visible] using hu
      exact (hf.2 u lt).trans (silent_spec u).symm)
    refine ⟨b,fun t ht => ?_⟩
    have hl : b.val ≤ t.val := ht
    apply (before.and ((G.digit_eq w b.val).and (loc_le.mp hl))).mono
    rintro i ⟨he,hb,hle⟩ hi
    let j : Fin (coord t.val i + 1) := ⟨coord b.val i,Nat.lt_succ_of_le hle⟩
    have hj : trunc (G.word w i) (coord t.val i+1) hi j = true := by
      rw [readBit,dite_eq_left (lt_of_le_of_lt hle hi)] at hb
      exact hb.trans hf.1
    refine ⟨decodeWord_first _ j hj ?_,iff_of_true ⟨j,hj⟩ e⟩
    intro k hk
    have hbit := he k.val hk
    rw [root_zero,readBit,dite_eq_left (lt_trans hk (lt_of_le_of_lt hle hi))] at hbit
    exact hbit
  · refine ⟨beginning hc,fun t _ => ?_⟩
    have empty := agree_prefix h.toClosed hc w root false t (by
      intro u _
      have hu := Bool.eq_false_iff.mpr (show (embed I w).val u ≠ true from fun h => e ⟨u,h⟩)
      exact hu.trans (silent_spec u).symm)
    apply (empty.and G.origin_eq).mono
    rintro i ⟨he,hi⟩ hn
    have hz : ¬∃ j, trunc (G.word w i) (coord t.val i+1) hn j = true := by
      rintro ⟨j,hj⟩
      have hbit := he j.val j.isLt
      rw [root_zero,readBit,dite_eq_left (lt_of_lt_of_le j.isLt hn)] at hbit
      exact absurd (hbit.symm.trans hj) (by decide)
    refine ⟨?_,iff_of_false hz e⟩
    rw [decodeWord_empty _ hz,decode_empty h hc e]
    exact hi.symm

theorem decode_stable (h : Rich G) (hc : G.Cut I) (w : Name) :
    ∃ b : Subtype I, ∀ t : Subtype I, b ≤ t →
      ∀ᶠ i in U, ∀ hi : coord t.val i < G.size i,
        decodeWord (trunc (G.word w i) (coord t.val i+1) hi) =
          coord (decode h hc (embed I w)).val i := by
  obtain ⟨b,hb⟩ := decode_and_has_stable h hc w
  exact ⟨b,fun t ht => (hb t ht).mono fun _ hi hl => (hi hl).1⟩

theorem has_stable (h : Rich G) (hc : G.Cut I) (w : Name) :
    ∃ b : Subtype I, ∀ t : Subtype I, b ≤ t →
      ∀ᶠ i in U, ∀ hi : coord t.val i < G.size i,
        (∃ j, trunc (G.word w i) (coord t.val i+1) hi j = true) ↔
          ∃ j, (embed I w).val j = true := by
  obtain ⟨b,hb⟩ := decode_and_has_stable h hc w
  exact ⟨b,fun t ht => (hb t ht).mono fun _ hi hl => (hi hl).2⟩

end
end Replay.Product.Family
