module

public import Cardinals.Triples.ConstructPack

/-!
# Slot rearrangement and one decoding step
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 6000000

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B M h D N T U X Y Z m l q z f y s I : V}

namespace Profile.Bottom.Restriction
open Profile.Matrix FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection

namespace Pack
variable {t : V}
variable {A J Z' : V} {E : V → V → Prop} {L : V → Prop} {G : V → V → V → Prop}

theorem prefix_exists (m n A : V) : ∃ D, Matches m n D A := by
  obtain ⟨I,hI⟩ := remove_slots n A
  let Q := fun i y => (i < m ∧ y = zget A i) ∨ ∃ j, i = m+j ∧ y = zget I j
  have d : 𝚺ᴬ₁-Relation Q := by unfold Q; definability
  have total (i : V) : ∃ y, Q i y := by
    rcases lt_or_ge i m with h|h
    · exact ⟨_,.inl ⟨h,rfl⟩⟩
    obtain ⟨j,rfl⟩ := le_iff_exists_add.mp h
    exact ⟨_,.inr ⟨j,rfl,rfl⟩⟩
  obtain ⟨D,map,dom,good⟩ := sigmaOne_skolem d (s := FFL.FirstOrder.Arithmetic.under (m+I)) (fun i _ => total i)
  have get (i) (hi : i < m+I) : Q i (zget D i) :=
    good _ _ (map.zget_mem (by simpa [dom] using hi))
  refine ⟨D,?_,?_⟩
  · intro i hi
    rcases get i (hi.trans_le le_self_add) with h|⟨j,rfl,_⟩
    · exact h.2
    exact (not_lt_of_ge le_self_add hi).elim
  intro i
  rw [add_comm i m,← hI]
  rcases lt_or_ge i I with hi|hi
  · rcases get (m+i) (add_lt_add_right hi m) with h|⟨j,e,hj⟩
    · exact (not_lt_of_ge le_self_add h.1).elim
    simpa only [add_left_cancel e] using hj
  rw [zget_far hi,zget_prop_not (.inr (by simpa [dom] using not_lt_of_ge (add_le_add le_rfl hi : m+I ≤ m+i)))]

theorem start_read (sat : Truth B E G L) (sf : IsSemiformula ℒₛₑₜ (n+1) t)
    (a : t+(n+1) ≤ B) (b : start n t+(n+1+1) ≤ B)
    (match' : Matches (n+1) (n+1) J A) (x : V) :
    G (start n t) (n+1+1) (prepend x J) ↔ G t (n+1) A := by
  refine sat.substitute ?_ (.inl ?_) (start_vec n) sf a b
  · intro i hi
    rw [(slots_spec 1 (n+1)).2 i hi,addrVal,bound_position,tl_addr,match'.1 i hi]
  intro i
  rw [← add_assoc,tl_addr,match'.2]

theorem perm_read (sat : Truth B E G L) (sf : IsSemiformula ℒₛₑₜ (m+1+1+1) u)
    (a : u+(m+1+1+1) ≤ B) (b : subst ℒₛₑₜ (perm m) u+(m+1+1+1+1) ≤ B)
    (left : Matches (m+1) (n+1) J A) (right : Matches (m+1+1) (n+1) D A)
    (x z : V) :
    G (subst ℒₛₑₜ (perm m) u) (m+1+1+1+1)
      (prepend z (prepend (zget A (m+1)) (prepend x J))) ↔
    G u (m+1+1+1) (prepend z D) := by
  refine sat.substitute ?_ (.inl ?_) (perm_vec m) sf a b
  · intro i hi
    rcases zero_or_succ i with rfl|⟨i,rfl⟩
    · simp [perm,addrVal,bound_position,hd_addr]
    rw [perm,nth_adjoin_succ,tl_addr]
    obtain ⟨len,read⟩ := slots_spec (1+1+1) (m+1)
    have h : i < m+1+1 := by simpa using hi
    rw [right.1 i h]
    rcases (lt_succ_iff_le.mp h).lt_or_eq with h|rfl
    · rw [concat_nth_lt _ _ (by rwa [len]),read i h,addrVal,bound_position,
        ← add_assoc,← add_assoc,tl_addr,tl_addr,tl_addr,left.1 i h]
    rw [concat_nth_len' _ _ len,addrVal,bound_position,addr1]
  intro i
  simp only [← add_assoc,tl_addr]
  simpa only [← add_assoc] using (left.2 i).trans (right.2 i).symm

variable {α : Type} [SetStructure α] [Nonempty α] [α↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {W : Matrix.Presentation E L α}

theorem pair_read (sat : Truth B E G L)
    (b : (⌜checkPair⌝ : V)+(m+1+1+1+1) ≤ B) (hx : L x) (hy : L y) (hz : L z) (J : V) :
    G ⌜checkPair⌝ (m+1+1+1+1) (prepend z (prepend y (prepend x J))) ↔
      W.obj _ hx = ⟨W.obj _ hy,W.obj _ hz⟩ₖ := by
  obtain ⟨D,hD⟩ := remove_slots (m+1) J
  have ok : Matches 0 (m+1) D J := ⟨by simp,by simpa using hD⟩
  have le : (0+1+1+1 : V) ≤ m+1+1+1+1 :=
    add_le_add (add_le_add (add_le_add zero_le le_rfl) le_rfl) le_rfl
  have e : ((3 : ℕ) : V) = 0+1+1+1 := by norm_num
  have f : IsSemiformula ℒₛₑₜ (0+1+1+1 : V) ⌜checkPair⌝ := by
    rw [← e]; exact Sentence.quote_isSemiformula checkPair
  have read := sat.read_standard checkPair (((one W hx D).push hy).push hz)
    (by rw [e]; exact (add_le_add le_rfl le).trans b)
  rw [e] at read
  rw [← padding sat f le b (((ok.cons x).cons y).cons z),read]
  simp [checkPair]

theorem wrap_read (sat : Truth B E G L) (de : ℒₒᵣ-relation E) (world : Profile.World E)
    (sf : IsSemiformula ℒₛₑₜ (m+1+1+1) u)
    (a : u+(m+1+1+1) ≤ B) (b : wrap m u+(m+1+1) ≤ B)
    (left : Matches (m+1) (n+1) J A) (right : Matches (m+1+1) (n+1) D A)
    (hx : L x) (hy : L (zget A (m+1))) (hz : L z)
    (pair : W.obj _ hx = ⟨W.obj _ hy,W.obj _ hz⟩ₖ) :
    G (wrap m u) (m+1+1) (prepend x J) ↔ G u (m+1+1+1) (prepend z D) := by
  let v := subst ℒₛₑₜ (perm m) u
  have f := check_form m
  have g := sf.subst (perm_vec m)
  have d : qqExs (qqAnd ⌜checkPair⌝ v)+(m+1+1+1) ≤ B := bindBudget b (by simp [wrap,v])
  have e : qqAnd ⌜checkPair⌝ v+(m+1+1+1+1) ≤ B := bindBudget d (by simp)
  have cost : v+(m+1+1+1+1) ≤ B := subBudget e (by simp)
  have read := perm_read sat sf a cost left right x z
  have body (y' z' : V) (h : L y') (k : L z') :=
    (sat.conj _ _ _ (prepend z' (prepend y' (prepend x J))) e f g).trans
      (and_congr (pair_read (W := W) sat (subBudget e (by simp)) hx h k J) Iff.rfl)
  rw [wrap,sat.exs _ _ _ b (IsSemiformula.exs.mpr (IsSemiformula.and.mpr ⟨f,g⟩)),← read]
  constructor
  · rintro ⟨y',h,r⟩
    obtain ⟨z',k,w⟩ := (sat.exs _ _ _ d (IsSemiformula.and.mpr ⟨f,g⟩)).mp r
    obtain ⟨eq,yes⟩ := (body y' z' h k).mp w
    obtain ⟨p,q⟩ := kpair_iff.mp (eq.symm.trans pair)
    have same : Equivalent E (prepend x J) (prepend x J) := fun _ => world.refl _
    exact (sat.exchange de world g cost ((same.cons (W.obj_eq.mp p)).cons (W.obj_eq.mp q))).mp yes
  intro h
  exact ⟨_,hy,(sat.exs _ _ _ d (IsSemiformula.and.mpr ⟨f,g⟩)).mpr
    ⟨_,hz,(body _ _ hy hz).mpr ⟨pair,h⟩⟩⟩

end Pack
end Profile.Bottom.Restriction
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
