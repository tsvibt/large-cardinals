module

public import Cardinals.Triples.RecordGate

/-!
# Admission of a source on the screened domain

Only the optional user filter needs an extra test. Everything else,
including both conflict checks, follows from the unflagged data.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 3500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace Records
open OnePair
variable {w B H h k x y p u v a z S U f r : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w} {d : LabelsPA.Filter V}
namespace Plan
variable (M : Plan t k B H hb d h)

def Extra := ∀ x p a, M.src.ok x p → M.Represents x p a →
  d.test w ((pool t k B H hb d h).prior w x a) x a

structure Ready : Prop where
  fields : M.Fields
  meaning : M.Meaning
  extra : M.Extra

theorem checks (cert : M.Ready) : M.source.Checks (pool t k B H hb d h) w := by
  intro x p a ok rep _ _
  have e := M.here rep
  have fields := cert.fields
  obtain ⟨ne,le,high⟩ := M.positive fields ok e
  refine ⟨M.fits fields ok e,M.stable fields ok rep,M.coherent fields ok rep,
    M.upward fields ok e,M.old fields ok rep,fun eq => (ne eq).elim,fun _ =>
    ⟨le,M.screen cert.meaning (M.returns fields) ok rep ne,
      M.shape fields ok rep,high,cert.extra _ _ _ ok rep⟩⟩

def index := M.source.index (pool t k B H hb d h) w

theorem index_def : ℒₒᵣ-function₂ M.index :=
  M.source.index_def (pool t k B H hb d h) t hb

theorem admit (cert : M.Ready) (ok : M.src.ok x p) :
    (pool t k B H hb d h).valid w x (M.index x p) ∧ M.Represents x p (M.index x p) :=
  M.source.admit (pool t k B H hb d h) t hb M.built_laws (M.checks cert) ok

theorem unique (cert : M.Ready) (ok : M.src.ok x p) :
    ∃! a, (pool t k B H hb d h).valid w x a ∧ M.Represents x p a :=
  ⟨_,M.admit cert ok,fun _ good =>
    M.source.unique (pool t k B H hb d h) t hb good (M.admit cert ok)⟩

theorem positive_index (cert : M.Ready) (ok : M.src.ok x p) :
    ¬leq w (π₁ (M.index x p)) (base w) :=
  (M.positive cert.fields ok (M.here (M.admit cert ok).2)).2.2

theorem jump_index (cert : M.Ready) (ok : M.src.ok x p) (l : Live w f x y) :
    jump w f x y (M.index x p) = M.index y (M.src.move f p) :=
  M.source.index_jump (pool t k B H hb d h) t hb M.built_laws (M.checks cert) ok l

theorem push_index (cert : M.Ready) {X Y : Labels (carrier w)} (ok : M.dom.valid X p)
    (j : Action t (point t B H)) (le : t.table.le (j.fn X) Y) (vy : Y ≠ t.table.e) :
    (Cell.domainAt t k B H hb d h).push j X Y (M.index X p) =
      M.index Y (M.dom.push j X Y p) :=
  M.jump_index cert ok (live_of hb j le vy)

theorem qualify (cert : M.Ready) (ok : M.src.ok (coord t S 0) p) :
    (Cell.guard t k B H hb d h).holds S (M.index (coord t S 0) p) ↔
      (M.first.K.holds S p ∧ M.second.holds S p) ∧
        Position t (M.head.spine p) S k (k+1) := by
  have rep := (M.admit cert ok).2
  rw [Cell.guard_iff,Cell.full]
  exact and_congr (M.first_exact rep) (M.eligible cert.meaning ok (M.here rep)
    (M.positive cert.fields ok (M.here rep)).1)

end Plan

def plain (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] : LabelsPA.Filter V where
  test w _ _ _ := w = w
  arith := by apply DefinableRel.comp (P := Eq) <;> infer_instance

theorem plain_ready (P : Plan t k B H hb (plain V) h)
    (fields : P.Fields) (m : P.Meaning) : P.Ready := ⟨fields,m,fun _ _ _ _ _ => rfl⟩

end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
