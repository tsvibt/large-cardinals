module
public import Replay.UniformDecode

@[expose] public section

/-! Encode the remaining play of a standard fight as a finite set of nodes.
At universal moves it suffices to merge one forest for each low word. An
arbitrary move with that key uses the very same append-table entry. -/
set_option autoImplicit false
namespace Replay.Host.Uniform

namespace Play

private theorem node_union {C D i Z S : ℕ} :
    node standard (C ||| D) i Z S ↔ node standard C i Z S ∨ node standard D i Z S := by
  simp only [node,standard,Nat.testBit_or,Bool.or_eq_true]

private theorem node_singleton {i Z S l Y T : ℕ} :
    node standard (2 ^ standard.pack [i,Z,S]) l Y T ↔ i = l ∧ Z = Y ∧ S = T := by
  change (2 ^ standard.pack [i,Z,S] : ℕ).testBit (standard.pack [l,Y,T]) = true ↔ _
  rw [Nat.testBit_two_pow,decide_eq_true_eq]
  constructor
  · intro h
    have he := Binary.pack_inj (standardBinary.pairing standardInduction standardLaws)
      (by rfl) h
    simpa only [List.cons.injEq,and_true] using he
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

variable {U : Spec ℕ} {p a w : ℕ} {leaf : ℕ → ℕ → Prop}

private def forest (U : Spec ℕ) (p a w : ℕ) (leaf : ℕ → ℕ → Prop) (C : ℕ) : Prop :=
  ∀ i Z S, node standard C i Z S → checkAt standardBinary U p a w leaf C i Z S

private theorem empty_forest : forest U p a w leaf 0 := by
  intro i Z S h
  simp only [node,standard,Nat.zero_testBit,Bool.false_eq_true] at h

private theorem check_mono {C D i Z S : ℕ}
    (sub : ∀ l Y T, node standard C l Y T → node standard D l Y T)
    (h : checkAt standardBinary U p a w leaf C i Z S) :
    checkAt standardBinary U p a w leaf D i Z S := by
  refine ⟨h.1,fun hi => ?_⟩
  obtain ⟨T,ho,hs,hex,hall⟩ := h.2 hi
  refine ⟨T,ho,hs,fun b => ?_,fun b x Z' ha => sub _ _ _ (hall b x Z' ha)⟩
  obtain ⟨x,hx⟩ := hex b
  exact ⟨x,fun Z' ha => sub _ _ _ (hx Z' ha)⟩

private theorem merge {C D : ℕ} (hc : forest U p a w leaf C)
    (hd : forest U p a w leaf D) : forest U p a w leaf (C ||| D) := by
  intro l Y T ht
  rcases node_union.mp ht with h | h
  · exact check_mono (fun _ _ _ hn => node_union.mpr (.inl hn)) (hc _ _ _ h)
  · exact check_mono (fun _ _ _ hn => node_union.mpr (.inr hn)) (hd _ _ _ h)

private theorem attach_root {C i Z S : ℕ} (hc : forest U p a w leaf C)
    (h : checkAt standardBinary U p a w leaf C i Z S) :
    replay standardBinary U p a w leaf i Z S := by
  refine ⟨C ||| 2 ^ standard.pack [i,Z,S],
    node_union.mpr (.inr (node_singleton.mpr ⟨rfl,rfl,rfl⟩)),?_⟩
  intro l Y T ht
  apply check_mono (C := C) (fun _ _ _ hn => node_union.mpr (.inl hn))
  rcases node_union.mp ht with hn | hn
  · exact hc _ _ _ hn
  obtain ⟨rfl,rfl,rfl⟩ := node_singleton.mp hn
  exact h

private theorem merge_range {i T : ℕ} {f : ℕ → ℕ}
    (h : ∀ x, replay standardBinary U p a w leaf i (f x) T) (n : ℕ) :
    ∃ C, forest U p a w leaf C ∧ ∀ x < n, node standard C i (f x) T := by
  induction n with
  | zero => exact ⟨0,empty_forest,fun _ hx => False.elim (Nat.not_lt_zero _ hx)⟩
  | succ n ih =>
    obtain ⟨C,hc,hn⟩ := ih
    obtain ⟨D,ht,hd⟩ := h n
    refine ⟨C ||| D,merge hc hd,fun x hx => node_union.mpr ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with rfl | lt
    · exact .inr ht
    · exact .inl (hn x lt)

private theorem all_children (e : Exact U) {zs : List ℕ} {T : ℕ}
    (h : ∀ x, replay standardBinary U p a w leaf (zs.length+1)
      (code standardBinary U.N (zs ++ [x])) T) :
    ∃ C, forest U p a w leaf C ∧
      ∀ x Z', add standardBinary U zs.length (code standardBinary U.N zs) x Z' →
        node standard C (zs.length+1) Z' T := by
  obtain ⟨C,hc,hn⟩ := merge_range (f := fun x => code standardBinary U.N (zs ++ [x]))
    h (2 ^ U.N)
  refine ⟨C,hc,fun x Z' ha => ?_⟩
  have hk : standardBinary.key x U.N = standardBinary.key (x % 2 ^ U.N) U.N := by
    change standardKey _ _ = standardKey _ _
    rw [standardKey,standardKey,Nat.mod_mod]
  unfold add at ha
  rw [hk] at ha
  rw [e.append zs _ _ ha]
  exact hn _ (Nat.mod_lt _ (Nat.two_pow_pos U.N))

/-- Assemble a standard replay for an arbitrary terminal test.
The witnesses below a universal move may differ between the finitely
many low-word representatives. -/
theorem encode (e : Exact U) (p a w : ℕ) (leaf : ℕ → ℕ → Prop)
    (F : ℕ → Bool → List ℕ → ℕ → Prop)
    (endRule : ∀ xs T, xs.length = U.D → F 0 (Format.turnAt xs.length) xs T →
      leaf (code standardBinary U.N xs) T)
    (stepRule : ∀ n b xs T, F (n+1) b xs T → more standardBinary U p a w F n b xs T)
    {S m : ℕ} {zs : List ℕ} (hd : m + zs.length = U.D)
    (h : F m (Format.turnAt zs.length) zs S) :
    replay standardBinary U p a w leaf zs.length (code standardBinary U.N zs) S := by
  induction m generalizing zs S with
  | zero =>
    rw [Nat.zero_add] at hd
    exact attach_root empty_forest ⟨fun _ => endRule zs S hd h,fun lt => (lt.ne hd).elim⟩
  | succ m ih =>
    obtain ⟨T,old,save,one,all⟩ := stepRule m _ _ _ h
    have less : zs.length < U.D := by omega
    unfold Format.saved at save
    rw [Natural.standard_num] at save
    have child (x : ℕ)
        (hx : F m (!(Format.turnAt zs.length)) (zs ++ [x]) T) :
        replay standardBinary U p a w leaf (zs.length+1)
          (code standardBinary U.N (zs ++ [x])) T := by
      have hm : m + (zs ++ [x]).length = U.D := by simp; omega
      rw [← show (zs ++ [x]).length = zs.length + 1 by simp]
      apply ih hm
      simpa only [List.length_append,List.length_singleton,Format.turnAt] using hx
    have own : standard.digit a standard.ops.base = Format.turnAt zs.length ↔
        standard.digit a standard.ops.base ≠ standard.digit zs.length standard.ops.base := by
      rw [turn,Bool.eq_not_iff]
      rfl
    by_cases b : standard.digit a standard.ops.base = standard.digit zs.length standard.ops.base
    · obtain ⟨C,hc,hn⟩ := all_children e (zs := zs) (T := T)
        (fun x => child x (all (fun he => own.mp he b) x))
      exact attach_root hc ⟨fun he => (less.ne he).elim,
        fun _ => ⟨T,old,save,fun ne => (ne b).elim,fun _ => hn⟩⟩
    obtain ⟨x,hx⟩ := one (own.mpr b)
    obtain ⟨C,hn,hc⟩ := child x hx
    refine attach_root hc ⟨fun he => (less.ne he).elim,
      fun _ => ⟨T,old,save,fun _ => ⟨x,fun Z' ha => ?_⟩,fun he => (b he).elim⟩⟩
    rw [e.append zs x Z' ha]
    exact hn

end Play

theorem format_of_output {U : Spec ℕ} (e : Exact U) {zs : List ℕ} {p a w v u : ℕ}
    (hd : zs.length = U.D)
    (ho : output standardBinary U p a w (code standardBinary U.N zs) v u) :
    (Format.mk (B := standardBinary) U.N U.cap U.D).output p a w zs v u := by
  refine ⟨ho.1,fun j hj => ?_⟩
  obtain ⟨Y,hy,he⟩ := ho.2 j hj
  rw [← hd] at hy
  rw [e.look zs _ _ hj hy] at he
  exact he

theorem tail_of_fight {U : Spec ℕ} (e : Exact U) {V k : ℕ} {s : Record ℕ}
    {P A p a w S m : ℕ} {zs : List ℕ} (hd : m + zs.length = U.D)
    (h : (Format.mk (B := standardBinary) U.N U.cap U.D).fight V k s P A p a w m
      (Format.turnAt zs.length) zs S) :
    tail standardBinary U V k s P A p a w zs.length (code standardBinary U.N zs) S :=
  Play.encode e p a w (finish standardBinary U V k s P A p a w)
    ((Format.mk (B := standardBinary) U.N U.cap U.D).fight V k s P A p a w)
    (fun _ _ hz hf v u ho => hf v u (format_of_output e hz ho))
    (fun _ _ _ _ hx => hx) hd h

end Replay.Host.Uniform
