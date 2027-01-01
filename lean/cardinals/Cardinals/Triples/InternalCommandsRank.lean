module

public import Cardinals.Triples.InternalCommands

/-!
# Commands as rank tests

A command denies every simultaneous instance of its premise matrix on
a permitted image. The witness can code a tuple of arbitrary internal
length. The entire query prefix through the command rank must survive,
even when the premises depend on fewer coordinates.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal
open Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {q : Bool} {g e s H h l i j k r S U W D X B n w a : V}
    {t : Valid q g e s} {b x y z : Labels s}

variable {L : Slots t b}

/-- The matrix evaluates all premises on one bound tuple. It is invariant
under replacing the prefix by a levelwise equal one. Qualifications of
new variables belong to the matrix. -/
structure Premises (L : Slots t b) (r : V) where
  sat : V → V → V → Prop
  defined : ℒₒᵣ-relation₃ sat
  change : ∀ {S U a z}, Column t r S → Column t r U →
    L.valid (point t S 0) a → (∀ j ≤ r, t.table.tie (point t S j) (point t U j)) →
    sat S a z → sat U a z

namespace Premises

def both (P Q : Premises L r) : Premises L r where
  sat S a z := P.sat S a z ∧ Q.sat S a z
  defined := Definable.and P.defined Q.defined
  change c d ha eq h := ⟨P.change c d ha eq h.1, Q.change c d ha eq h.2⟩

def raise (P : Premises L i) (ir : i ≤ r) : Premises L r where
  sat := P.sat
  defined := P.defined
  change c d ha eq h := P.change (c.truncate ir) (d.truncate ir) ha
    (fun j ji => eq j (ji.trans ir)) h

/-- The one-premise unbound case ignores the witness code. -/
def unbound (A : RankTest L r) : Premises L r where
  sat S a _ := A.holds S a
  defined := by
    have := A.defined
    apply DefinableRel.comp (P := A.holds) <;> infer_instance
  change c d ha eq h := A.agree c d ha eq h

def Failure (P : Premises L r) (S a : V) : Prop :=
  ∃ (f : Action t b) (U z : V), Column t (r+1) U ∧ f.Sends (r+1) S U ∧
    P.sat U (L.push f (point t S 0) (point t U 0) a) z

/-- All quantifiers in failure are arithmetic, including the action and its
prefix image. The proof needs no uniform satisfaction predicate. -/
theorem failure_arith (P : Premises L r) : ℒₒᵣ-relation P.Failure := by
  have ds := L.send_defined
  have dp := P.defined
  have d : ℒₒᵣ-relation[V] (fun S a => ∃ n w U z, Allowed t b n w ∧ Column t (r+1) U ∧
      (∀ j ≤ r+1, ties q g e (run n g w (coord t S j)) (coord t U j)) ∧
        P.sat U (L.send n w (coord t S 0) (coord t U 0) a) z) := by
    apply Definable.exs
    apply Definable.exs
    apply Definable.exs
    apply Definable.exs
    apply Definable.and
    · apply DefinableRel.comp (P := Allowed t b) <;> infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := Column t) <;> infer_instance
    apply Definable.and
    · apply Definable.all
      apply Definable.imp
      · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
      apply DefinableRel₄.comp (P := ties q)
      · infer_instance
      · infer_instance
      · apply DefinableFunction₄.comp (F := run)
        · infer_instance
        · infer_instance
        · infer_instance
        · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    apply DefinableRel₃.comp (P := P.sat)
    · infer_instance
    · apply DefinableFunction₅.comp (F := L.send)
      · infer_instance
      · infer_instance
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      · infer_instance
    · infer_instance
  refine d.of_iff ?_
  intro v
  constructor
  · rintro ⟨f,U,z,c,eq,h⟩
    exact ⟨f.length,f.code,U,z,f.allowed,c,fun j hj =>
      (t.rep.tied (f.fn (point t (v 0) j)) (point t U j)).mpr (eq j hj),h⟩
  · rintro ⟨n,w,U,z,ok,c,eq,h⟩
    let f : Action t b := ⟨n,w,ok⟩
    exact ⟨f,U,z,c,fun j hj =>
      (t.rep.tied (f.fn (point t (v 0) j)) (point t U j)).mp (eq j hj),h⟩

theorem Failure.pull {P : Premises L r}
    (d : Column t (r+1) U) (ha : L.valid (point t S 0) a)
    (f : Action t b) (eq : f.Sends (r+1) S U)
    (bad : P.Failure U (L.push f (point t S 0) (point t U 0) a)) :
    P.Failure S a := by
  obtain ⟨j,W,z,c,ej,h⟩ := bad
  obtain ⟨m,hm⟩ := f.compose j
  refine ⟨m,W,z,c,eq.comp ej hm,?_⟩
  have push := L.compose f j m _ _ _ _ hm ha (eq 0 zero_le).1 d.start
    (ej 0 zero_le).1 c.start
  unfold Slots.push at h ⊢
  rwa [push] at h

theorem Failure.lower {P : Premises L r}
    (c : Column t (r+1) S) (d : Column t (r+1) U) (ha : L.valid (point t S 0) a)
    (rise : Raised t (r+1) S U)
    (bad : P.Failure U (L.extend (point t S 0) (point t U 0) a)) :
    P.Failure S a := by
  obtain ⟨f,W,z,cw,fw,h⟩ := bad
  have live := t.table.tie_ne_of_le (f.map.le rise.last) (fw.live cw)
  obtain ⟨D,cd,fd⟩ := f.image c live
  have aligned (j) (jr : j ≤ r) : t.table.tie (point t W j) (point t D j) := by
    have lt := le_iff_lt_succ.mp jr
    exact t.table.tie_trans (t.table.tie_symm (fw j lt.le))
      (t.table.tie_trans (f.map.tie (t.table.tie_symm (rise.earlier j lt))) (fd j lt.le))
  have start := rise.mono zero_le
  have high := (fw 0 zero_le).1
  have low := t.table.le_trans (f.map.le start) high
  rw [L.push_extend f ha start d.start high cw.start] at h
  have got := P.change (cw.truncate (lt_add_one r).le) (cd.truncate (lt_add_one r).le)
    (L.push_valid f ha low cw.start) aligned h
  rw [L.push_tied f ha low cw.start (aligned 0 zero_le) cd.start] at got
  exact ⟨f,D,z,cd,fd,got⟩

/-- The command [z; Δ] has rank one above the premise bound. -/
def command (P : Premises L r) : RankTest L (r+1) where
  holds S a := ¬P.Failure S a
  defined := Definable.not P.failure_arith
  image _ d ha f eq h bad := h (bad.pull d ha f eq)
  grow c d ha rise h bad := h (bad.lower c d ha rise)

theorem command_iff (P : Premises L r) (S a : V) :
    P.command.holds S a ↔ ¬P.Failure S a := Iff.rfl

end Premises

def RankTest.K (A : RankTest L r) := (Premises.unbound A).command


/-- Instantiation at the identity only uses the command rank. -/
theorem Premises.deny (P : Premises L r) (c : Column t (r+1) S)
    (ha : L.valid (point t S 0) a) (cmd : P.command.holds S a) (z : V) : ¬P.sat S a z := by
  intro v
  refine cmd ⟨.unit t b,S,z,c,?_,?_⟩
  · intro j _
    rw [Action.unit_apply]
    exact t.table.tie_refl _
  · change P.sat S (L.extend (point t S 0) (point t S 0) a) z
    rwa [L.extend_tied ha (t.table.tie_refl _) c.start]

theorem RankTest.conflict (A : RankTest L r) (c : Column t (r+1) S)
    (ha : L.valid (point t S 0) a) (neg : A.K.holds S a) : ¬A.holds S a :=
  (Premises.unbound A).deny c ha neg 0

/-- An unbound outer command forbidding the actual premises and the
inner command forces an instance of the latter's matrix on some image. -/
theorem Premises.force_failure (P : Premises L r) (G : RankTest L (r+1))
    (c : Column t (r+1+1) S) (ha : L.valid (point t S 0) a)
    (outer : ((Premises.unbound G).both (.unbound P.command)).command.holds S a)
    (actual : G.holds S a) : P.Failure S a := by
  by_contra bad
  exact ((Premises.unbound G).both (.unbound P.command)).deny c ha outer 0 ⟨actual,bad⟩

end Cardinals.Triples.Code.Internal
end
