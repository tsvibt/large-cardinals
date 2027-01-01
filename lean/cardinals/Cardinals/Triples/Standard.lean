module

public import Cardinals.Triples.Statements
public import Cardinals.Triples.Extraction

/-! The standard interpretation of each arithmetic sentence is exactly the
finite-table question. Both directions include every requested size. -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples
namespace Code
open IsMapping

/-- Store any finite array in the arithmetic graph coding. -/
theorem array (n : ℕ) (f : Fin n → ℕ) :
    ∃ g : ℕ, IsMapping g ∧ domain g = under n ∧ ∀ i : Fin n, ⟪i.val, f i⟫ ∈ g := by
  induction n with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    obtain ⟨b,hb,db,vb⟩ := ih (fun i => f i.castSucc)
    refine ⟨insert ⟪n, f (Fin.last n)⟫ b, hb.insert (by simp [db]), by simp [db], ?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · exact mem_bitInsert_iff.mpr (.inr (vb j))

theorem lookup {n : ℕ} (f : Fin n → ℕ) :
    ∃ g : ℕ, ∀ i : Fin n, zget g i = f i := by
  obtain ⟨g,hg,_,a⟩ := array n f
  exact ⟨g, fun i => hg.zget_eq_of_mem (a i)⟩

theorem store {q : Bool} {k : ℕ} (T : Table (Fin k) (exponent q)) :
    ∃ g : ℕ, Rep T Fin.val g T.e.val (under k) := by
  choose row hr using fun x => lookup (fun y => (T.op x y).val)
  obtain ⟨g,hg⟩ := lookup row
  refine ⟨g, Fin.val_injective, ?_, rfl, ?_⟩
  · intro z
    rw [mem_under_iff]
    exact ⟨fun hz => ⟨⟨z,hz⟩, rfl⟩, by rintro ⟨x,rfl⟩; exact x.isLt⟩
  · intro x y
    rw [op, hg, hr]

theorem thin {α ι κ : Type*} [LT ι] [LT κ] {r : ℕ} {q : Bool} {T : Table α r}
    {m : ι → α} (h : Spec q T m) (f : κ → ι) (hf : ∀ i j, i < j → f i < f j) :
    Spec q T (m ∘ f) := by
  cases q
  · obtain ⟨⟨t,s⟩,a,b⟩ := show T.IsF m from h
    exact show T.IsF (m ∘ f) from ⟨⟨fun i => t _, fun i j h => s _ _ (hf i j h)⟩,
      fun i j k u v => a _ _ _ (hf _ _ u) (hf _ _ v),
      fun i j k l u v w => b _ _ _ _ (hf _ _ u) (hf _ _ v) (hf _ _ w)⟩
  · obtain ⟨⟨t,s⟩,b⟩ := show T.IsQ m from h
    exact show T.IsQ (m ∘ f) from ⟨⟨fun i => t _, fun i j h => s _ _ (hf i j h)⟩,
      fun i j k l u v w => b _ _ _ _ (hf _ _ u) (hf _ _ v) (hf _ _ w)⟩

def Witness (q : Bool) (n : ℕ) :=
  ∃ k : ℕ, ∃ T : Table (Fin k) (exponent q), ∃ p : Fin n → Fin k, Spec q T p

theorem encode {q : Bool} {n : ℕ} (h : Witness q n) : ∃ w, Check q n w := by
  obtain ⟨k,T,p,hp⟩ := h
  obtain ⟨g,r⟩ := store T
  obtain ⟨m,hm⟩ := lookup (fun i => (p i).val)
  let a (i : Idx n) : Fin n := ⟨i.val,i.property⟩
  exact ((r.data (p := p ∘ a) (m := m) (fun i => hm (a i))).mpr
    (thin hp a (fun _ _ h => h))).bound

theorem decode {q : Bool} {n : ℕ} (h : ∃ w, Check q n w) : Witness q n := by
  obtain ⟨_,_,_,_,_,s,_,_,_,d⟩ := h
  have : Finite (Labels s) :=
    Finite.of_injective (fun x : Labels s => (⟨x.val,lt_of_mem x.property⟩ : Fin s))
      (fun _ _ eq => Subtype.ext (congrArg Fin.val eq))
  let a (i : Fin n) : Idx n := ⟨i.val,i.isLt⟩
  have t := thin d.spec a (fun _ _ h => h)
  cases q
  · exact d.1.table.finF (m := d.2.1.read ∘ a) t
  · exact d.1.table.finQ (m := d.2.1.read ∘ a) t

theorem standard (q : Bool) (n : ℕ) : (∃ w, (problem q).check n w) ↔ Witness q n :=
  ⟨decode, encode⟩

end Code

open Code

theorem F_iff : (ℕ↓[ℒₒᵣ] ⊧ F) ↔
    ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p := by
  rw [F, Presentation.models_iff]
  exact forall_congr' (standard false)

theorem Q_iff : (ℕ↓[ℒₒᵣ] ⊧ Q) ↔
    ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 4, ∃ p : Fin n → Fin k, T.IsQ p := by
  rw [Q, Presentation.models_iff]
  exact forall_congr' (standard true)

theorem cut_witness (n : ℕ) (h : Witness true (n + 3)) : Witness false n :=
  decode (cut n (encode h))

end Cardinals.Triples
end
