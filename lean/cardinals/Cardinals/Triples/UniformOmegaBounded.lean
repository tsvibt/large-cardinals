module

public import Cardinals.Triples.UniformOmegaShifted

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Cardinals.Triples.Reflection Cardinals.Omega
namespace Cardinals.Triples.UniformOmega
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {T : SetTheory} [T.Presentation 𝚺 1]

open Entailment
local notation "U" => Theory.internalize V T
local notation "Frm" => Bootstrapping.Semiformula V ℒₛₑₜ
local notation "bv'" => Bootstrapping.Semiterm.bvar
local notation "fv'" => Bootstrapping.Semiterm.fvar

open scoped Cardinals.Triples.Internal
open Bootstrapping.Arithmetic

theorem produces_all (base : 𝗭 ⊆ T) (x y : V) :
    Produces T x y (qqAll x) (fun _ a _ => qqAll a) := by
  simpa only [qqAll, Nat.cast_ofNat] using
    Produces.succ base (Produces.paired base (produces_const T x y 6) (produces_left base x y))

theorem ball_guard (base : 𝗭 ⊆ T) (u p : V) :
    Produces T u p (qqNLT (^#0) u) (fun _ a _ => qqNLT (^#0) a) := by
  have z : Produces T u p 0 (fun _ _ _ => 0) := by simpa using produces_const T u p 0
  have t := Produces.succ base (Produces.paired base z z)
  have q := Produces.succ base (Produces.paired base (produces_left base u p) z)
  have w := Produces.succ base (Produces.paired base t q)
  have ht : Produces T u p 2 (fun _ _ _ => 2) := by simpa using produces_const T u p 2
  simpa only [qqNLT, qqNRel, qqBvar, adjoin_def, Nat.cast_one] using
    Produces.succ base (Produces.paired base (produces_const T u p 1)
      (Produces.paired base ht (Produces.paired base (produces_const T u p ltIndex) w)))

theorem ball_body (base : 𝗭 ⊆ T) (u p v : V) (f : Op) (hv : Produces T u p v f) :
    Produces T u p (qqOr v p) (fun W a b => qqOr (f W a b) b) :=
  Produces.comp base hv (produces_right base u p) (produces_or base v p)

theorem ball_wrap (base : 𝗭 ⊆ T) (u p v : V) (f : Op) (hv : Produces T u p v f) :
    Produces T u p (qqAll v) (fun W a b => qqAll (f W a b)) :=
  by
    simpa only [qqAll, Nat.cast_ofNat] using
      Produces.succ base (Produces.paired base (produces_const T u p 6) hv)

theorem produces_ball (base : 𝗭 ⊆ T) (u p : V) :
    Produces T u p (qqBall u p) (fun _ a b => qqBall a b) := by
  exact ball_wrap base u p _ _ (ball_body base u p _ _ (ball_guard base u p))

theorem checks_ball (base : 𝗭 ⊆ T) {u p : V}
    (hu : Checks T u shifted) (hp : Checks T p boundedCode) :
    Checks T (qqBall u p) boundedCode := by
  obtain ⟨P,d,h⟩ := produces_ball base u p
  refine check_mix base d hu hp ?_
  intro W a b c hc ha hb
  rw [boundedCode_iff, h W a b c hc]
  obtain ⟨t,ht,rfl⟩ := (shifted_iff W a).mp ha
  obtain ⟨h₁,h₂⟩ := (boundedCode_iff W b).mp hb
  exact ⟨IsBounded.ball ht h₁, by simp [qqBall, qqNLT, ht.termBShift, h₂]⟩

theorem bex_guard (base : 𝗭 ⊆ T) (u p : V) :
    Produces T u p (qqLT (^#0) u) (fun _ a _ => qqLT (^#0) a) := by
  have z : Produces T u p 0 (fun _ _ _ => 0) := by simpa using produces_const T u p 0
  have t := Produces.succ base (Produces.paired base z z)
  have q := Produces.succ base (Produces.paired base (produces_left base u p) z)
  have w := Produces.succ base (Produces.paired base t q)
  have ht : Produces T u p 2 (fun _ _ _ => 2) := by simpa using produces_const T u p 2
  simpa only [qqLT, qqRel, qqBvar, adjoin_def, Nat.cast_zero] using
    Produces.succ base (Produces.paired base (produces_const T u p 0)
      (Produces.paired base ht (Produces.paired base (produces_const T u p ltIndex) w)))

theorem bex_body (base : 𝗭 ⊆ T) (u p v : V) (f : Op) (hv : Produces T u p v f) :
    Produces T u p (qqAnd v p) (fun W a b => qqAnd (f W a b) b) :=
  Produces.comp base hv (produces_right base u p) (produces_and base v p)

theorem bex_wrap (base : 𝗭 ⊆ T) (u p v : V) (f : Op) (hv : Produces T u p v f) :
    Produces T u p (qqExs v) (fun W a b => qqExs (f W a b)) :=
  by
    simpa only [qqExs, Nat.cast_ofNat] using
      Produces.succ base (Produces.paired base (produces_const T u p 7) hv)

theorem produces_bex (base : 𝗭 ⊆ T) (u p : V) :
    Produces T u p (qqBex u p) (fun _ a b => qqBex a b) := by
  exact bex_wrap base u p _ _ (bex_body base u p _ _ (bex_guard base u p))

theorem checks_bex (base : 𝗭 ⊆ T) {u p : V}
    (hu : Checks T u shifted) (hp : Checks T p boundedCode) :
    Checks T (qqBex u p) boundedCode := by
  obtain ⟨P,d,h⟩ := produces_bex base u p
  refine check_mix base d hu hp ?_
  intro W a b c hc ha hb
  rw [boundedCode_iff, h W a b c hc]
  obtain ⟨t,ht,rfl⟩ := (shifted_iff W a).mp ha
  obtain ⟨h₁,h₂⟩ := (boundedCode_iff W b).mp hb
  exact ⟨IsBounded.bex ht h₁, by simp [qqBex, qqLT, ht.termBShift, h₂]⟩

theorem checks_bounded (base : 𝗭 ⊆ T) {p : V} (hp : IsBounded p) :
    IsUFormula ℒₒᵣ p → Checks T p boundedCode := by
  induction hp using IsBounded.induction 𝚺 with
  | definable =>
    simp only [Checks, numAt, numberFormula, Bootstrapping.Semiformula.val_imp,
      Bootstrapping.Semiformula.val_substs]
    definability
  | verum => exact fun _ => (top_matches base).1
  | falsum => exact fun _ => (bot_matches base).1
  | rel k r v =>
    intro h
    obtain ⟨hr,hv⟩ := IsUFormula.rel.mp h
    have hk := (isRel_iff_LOR.mp hr).elim And.left And.left
    subst k
    obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh.symm
    obtain ⟨ha,hb⟩ := IsUTermVec.mkSeq₂_iff.mp hv
    have ta := (checks_shifted base ha).1
    have tb := (checks_shifted base hb).1
    rcases isRel_iff_LOR.mp hr with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact checks_rel base ta tb .eq
    · exact checks_rel base ta tb .lt
  | nrel k r v =>
    intro h
    obtain ⟨hr,hv⟩ := IsUFormula.nrel.mp h
    have hk := (isRel_iff_LOR.mp hr).elim And.left And.left
    subst k
    obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh.symm
    obtain ⟨ha,hb⟩ := IsUTermVec.mkSeq₂_iff.mp hv
    have ta := (checks_shifted base ha).1
    have tb := (checks_shifted base hb).1
    rcases isRel_iff_LOR.mp hr with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact checks_nrel base ta tb .eq
    · exact checks_nrel base ta tb .lt
  | and p q _ _ ih jh =>
    intro h
    obtain ⟨hp,hq⟩ := IsUFormula.and.mp h
    obtain ⟨P,d,e⟩ := produces_and base p q
    refine checks_node base d (ih hp) (jh hq) ?_
    intro W a b c hc ha hb
    obtain ⟨pa,qa⟩ := (boundedCode_iff W a).mp ha
    obtain ⟨pb,qb⟩ := (boundedCode_iff W b).mp hb
    simp [e W a b c hc, pa, qa, pb, qb]
  | or p q _ _ ih jh =>
    intro h
    obtain ⟨hp,hq⟩ := IsUFormula.or.mp h
    obtain ⟨P,d,e⟩ := produces_or base p q
    refine checks_node base d (ih hp) (jh hq) ?_
    intro W a b c hc ha hb
    obtain ⟨pa,qa⟩ := (boundedCode_iff W a).mp ha
    obtain ⟨pb,qb⟩ := (boundedCode_iff W b).mp hb
    simp [e W a b c hc, pa, qa, pb, qb]
  | ball t p ht _ ih =>
    intro h
    apply checks_ball base (checks_shifted base ht).2
    exact ih (by simpa [qqBall, qqNLT, ht.termBShift] using h)
  | bex t p ht _ ih =>
    intro h
    apply checks_bex base (checks_shifted base ht).2
    exact ih (by simpa [qqBex, qqLT, ht.termBShift] using h)

end Cardinals.Triples.UniformOmega
end
