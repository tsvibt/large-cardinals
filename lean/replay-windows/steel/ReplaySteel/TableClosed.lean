module
public import ReplaySteel.TableRead

@[expose] public section
/-! The uniform prefix certificate at arbitrary internal depth. -/
open FirstOrder FirstOrder.Language SetModel Replay.Host
namespace ReplaySteel.Internal.Numerals
open ReplaySteel.Internal.Finite
noncomputable section
variable {V : Type} [L.Structure V] [IsZFC V] {h : NatObj V} {U : Uniform.Spec (NatObj V)}

theorem zero_le_obj (d : NatObj V) : zero ≤ d := fun _ t => (notMem_empty _ t).elim

theorem next_le {i d : NatObj V} (h : i < d) : next i ≤ d := by
  intro j hj
  rcases mem_succ.1 hj with lt|rfl
  · exact d.ord.trans lt h
  exact h

theorem Tables.closed (t : Tables h U) : Uniform.closed (binary V) U := by
  obtain ⟨r,hr⟩ := blank_state (V := V)
  refine ⟨(t.rep_iff zero zero).2 ⟨zero_le_obj _,r,hr,(suffix_zero _ _ _).symm⟩,?_,?_,?_⟩
  · intro w
    apply (t.add_iff _ _ _ _).2
    rw [t.horizon]
    exact ⟨zero_le_obj _,r,hr,(suffix_zero _ _ _).symm,(suffix_zero _ _ _).symm⟩
  · intro j hj
    rw [t.horizon] at hj
    exact (t.view_iff _ _ _ _).2
      ⟨zero_le_obj _,hj,r,hr,(suffix_zero _ _ _).symm,(suffix_zero _ _ _).symm⟩
  intro i Z x hi
  have bound : (probe V).ops.next i ≤ U.D := next_le hi
  refine ⟨?_,?_,?_⟩
  · intro rep
    obtain ⟨_,q,hq,eq⟩ := (t.rep_iff _ _).1 rep
    obtain ⟨p,hp,e⟩ := prepend i.mem x.val q hq
    refine (t.rep_iff _ _).2 ⟨bound,p,hp,?_⟩
    rw [t.horizon]
    change pair (prefixNumber x.val h.val) Z.val = suffix (succ i.val) h.val p ∅
    rw [eq,e _ h.mem]
  · intro w Y add
    obtain ⟨_,q,hq,eq,g⟩ := (t.add_iff _ _ _ _).1 add
    obtain ⟨p,hp,e⟩ := prepend i.mem x.val q hq
    refine (t.add_iff _ _ _ _).2 ⟨bound,p,hp,?_,?_⟩
    · rw [t.horizon]
      change pair (prefixNumber x.val h.val) Z.val = suffix (succ i.val) h.val p ∅
      rw [eq,e _ h.mem]
    rw [t.horizon]
    change pair (prefixNumber x.val h.val) Y.val = appended (succ i.val) h.val p w.val
    rw [g,appended,appended,e _ h.mem]
  intro j Y view
  obtain ⟨_,hj,q,hq,eq,g⟩ := (t.view_iff _ _ _ _).1 view
  obtain ⟨p,hp,e⟩ := prepend i.mem x.val q hq
  refine (t.view_iff _ _ _ _).2 ⟨bound,hj,p,hp,?_,?_⟩
  · rw [t.horizon]
    change pair (prefixNumber x.val h.val) Z.val = suffix (succ i.val) h.val p ∅
    rw [eq,e _ h.mem]
  change pair (prefixNumber x.val j.val) Y.val = suffix (succ i.val) j.val p ∅
  rw [g,e _ j.mem]

/-- The same three numbers serve every capacity. -/
theorem uniform_tables (n d : NatObj V) (hn : zero < n) :
    ∃ (h L J H : NatObj V), n = next h ∧ ∀ cap,
      Tables h ⟨n,cap,d,L,J,H⟩ ∧ Uniform.closed (binary V) ⟨n,cap,d,L,J,H⟩ := by
  obtain ⟨v,hv,e⟩ := (omega_cases n.mem).resolve_left (fun t => notMem_empty _
    (show zero.val ∈ (∅ : V) from t ▸ (show zero.val ∈ n.val from hn)))
  let h : NatObj V := ⟨v,hv⟩
  have ne : n = next h := NatObj.ext e
  obtain ⟨L,J,H,t⟩ := tables h d
  subst n
  exact ⟨h,L,J,H,rfl,fun cap => ⟨t cap,(t cap).closed⟩⟩

theorem horizons_with_tables {f : V} (hf : WoodinSequence f) (k : NatObj V) (hk : zero < k) :
    ∃ n : NatObj V, k < n ∧ (∀ G, OpeningNumbers k n G) ∧
      ∃ (h L J H : NatObj V), n = next h ∧ ∀ cap,
        Tables h ⟨n,cap,k,L,J,H⟩ ∧ Uniform.closed (binary V) ⟨n,cap,k,L,J,H⟩ := by
  obtain ⟨n,lt,op⟩ := numerical_horizons hf k hk
  exact ⟨n,lt,op,uniform_tables n k (lt_trans hk lt)⟩

end
end ReplaySteel.Internal.Numerals
