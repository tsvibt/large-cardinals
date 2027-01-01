module

public import Cardinals.Triples.SelectionCompression

/-!
# Selection of a qualified command

The two directions have different finite inputs. To rule out a selected
instance, evaluate the named tuple at the identity in one common trial.
To get a fresh instance in the absence of the command, use compression
and the fair schedule. No choice of a witness shared by different tables
is needed. The name of the tuple, however, must be fixed.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection
open Language

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Requests
variable (Q : Requests M) (T : Trials M) {s c : M}

def premises (c z p : M) : Prop := p ∈ Q.package ⟪0,c⟫ z

/-- Local coding obligations for a command on previously named arguments.
Only tuples admitting the full qualification package can be used. -/
structure Rule (c : M) : Prop where
  sound : ∀ z, Q.eligible ⟪0,c⟫ z →
    Layout.Sound T (Q.need ⟪0,c⟫) c (Q.package ⟪0,c⟫ z)
  fresh : ∀ u, T.Open u → Extends (Q.need ⟪0,c⟫) u →
    ∃ z, Q.eligible ⟪0,c⟫ z ∧ Layout.Encodes T u c (Q.package ⟪0,c⟫ z)

theorem command (hs : T.Open s) (ready : ∀ p ∈ Q.need ⟪0,c⟫, Q.chosen T s p)
    (rule : Q.Rule T c) :
    Command (Q.chosen T s) c (Q.eligible ⟪0,c⟫) (Q.premises c) := by
  constructor
  · rintro hc ⟨z,hz,hp⟩
    obtain ⟨h,l,decode⟩ := rule.sound z hz
    have all : ∀ p ∈ insert c (Q.need ⟪0,c⟫ ∪ Q.package ⟪0,c⟫ z), Q.chosen T s p := by
      intro p pm
      rcases mem_bitInsert_iff.mp pm with rfl | m
      · exact hc
      exact (mem_cup_iff.mp m).elim (ready p) (hp p)
    obtain ⟨w,cap,sat⟩ := (Q.plan T).common hs all h l
    obtain ⟨cmd,ok⟩ := T.fits_insert.mp sat
    obtain ⟨D,_,_,_,_,good,test,read⟩ := decode w cap
      (fun p m => ok p (mem_cup_iff.mpr (.inl m)))
      (fun p m => ok p (mem_cup_iff.mpr (.inr m)))
    exact D.no_conflict good (read cmd) test
  intro no
  have step (u : M) (hu : T.Open u) (inc : Extends (Q.need ⟪0,c⟫) u) :
      Q.Possible T ⟪0,c⟫ u := by
    obtain ⟨z,hz,enc⟩ := rule.fresh u hu inc
    rcases Layout.alternative hu enc with ok | ok
    · exact .inr ⟨z,hz,ok⟩
    · exact .inl ⟨c,rfl,ok⟩
  rcases Q.meet T hs ready step with ⟨d,eq,sel⟩ | answer
  · have h : c = d := by simpa using congrArg pi₂ eq
    rwa [h]
  exact (no answer).elim

/-- A program needs an explicit code for each family of premises.
This is a syntactic correspondence, independent of the trial semantics. -/
structure Presents (c : M) (E : M → Prop) (P : M → M → Prop) : Prop where
  eligible : ∀ z, Q.eligible ⟪0,c⟫ z ↔ E z
  package : ∀ z, E z → ∀ p, Q.premises c z p ↔ P z p

theorem command_of_presentation {E : M → Prop} {P : M → M → Prop}
    (hs : T.Open s) (ready : ∀ p ∈ Q.need ⟪0,c⟫, Q.chosen T s p)
    (rule : Q.Rule T c) (pres : Q.Presents c E P) :
    Command (Q.chosen T s) c E P := by
  refine Iff.trans (Q.command T hs ready rule) (not_congr ?_)
  refine exists_congr fun z => ?_
  rw [pres.eligible]
  exact and_congr_right fun e =>
    forall_congr' fun p => imp_congr_left (pres.package z e p)

theorem rejection {a : M}
    (hs : T.Open s) (ready : ∀ p ∈ Q.need ⟪0,c⟫, Q.chosen T s p)
    (rule : Q.Rule T c) (pres : Q.Presents c (fun z => z = 0) (fun _ p => p = a)) :
    Rejects (Q.chosen T s) c a :=
  (Q.command_of_presentation T hs ready rule pres).unbound

end Requests
end Cardinals.Triples.Selection
end
