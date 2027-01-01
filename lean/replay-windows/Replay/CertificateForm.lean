module
public import Replay.CertificateAtoms

@[expose] public section

/-! The fixed-depth numerical verifier is a first-order predicate.
The horizon, code width, root budget and certificate are arbitrary terms.
Quantification over histories expands to a finite conjunction of blocks
of host number quantifiers. No quantification over internal sets of
positions is added to the language. -/
set_option autoImplicit false
namespace Replay.Host
variable {X : Type} [LinearOrder X] {R : Probe X} {B : Binary R} {T : Type} [Frame X T]

namespace Binary

/-- Expand all prefixes of lengths below d. The truth value for a
given length may depend on that length as an external natural. -/
theorem all_prefixes (B : Binary R) (d : ℕ) (p : T → ℕ → List X → Prop)
    (hp : ∀ m, ∀ {W : Type} [Frame X W] (f : W → T), (∀ g, B.Term g → B.Term (g ∘ f)) →
      ∀ zs : List (W → X), (∀ g ∈ zs, B.Term g) →
      B.Form (fun w => p (f w) m (zs.map (fun g => g w)))) :
    B.Form (fun t => ∀ zs : List X, zs.length < d → p t zs.length zs) := by
  induction d with
  | zero =>
    simp only [Nat.not_lt_zero,false_implies,implies_true]
    have e : B.Form (fun _ : T => R.ops.base = R.ops.base) := .eq (.const _) (.const _)
    simpa only [eq_self] using e
  | succ d ih =>
    have htest := B.exists_list_form d (fun t zs => ¬ p t d zs)
      (fun f hf zs hz => .neg (hp d f hf zs hz))
    have e : (fun t => ∀ zs : List X, zs.length < d+1 → p t zs.length zs) =
        (fun t => (∀ zs : List X, zs.length < d → p t zs.length zs) ∧
          ¬ ∃ zs : List X, zs.length = d ∧ ¬ p t d zs) := by
      funext t
      apply propext
      constructor
      · intro h
        refine ⟨fun zs hl => h zs (Nat.lt_succ_of_lt hl),?_⟩
        rintro ⟨zs,hl,hn⟩
        exact hn (hl ▸ h zs (by omega))
      · rintro ⟨hs,hn⟩ zs hl
        rcases (Nat.le_of_lt_succ hl).eq_or_lt with he|ht
        · rw [he]
          exact of_not_not (fun h => hn ⟨zs,he,h⟩)
        · exact hs _ ht
    rw [e]
    exact .conj ih (.neg htest)

end Binary


namespace Format
open Binary
variable {N cap v k P A p a w S : T → X} {s : T → Record X} {zs : List (T → X)}

/-- Unroll the fixed number of residual moves. A new bound variable
for the ledger and one for the move suffice at each stage. -/
theorem fight_form (d : ℕ) (hN : B.Term N) (hcap : B.Term cap)
    (hv : B.Term v) (hk : B.Term k) (hs : Record.Terms B s)
    (hP : B.Term P) (hA : B.Term A) (hp : B.Term p) (ha : B.Term a) (hw : B.Term w)
    (hzs : ∀ g ∈ zs, B.Term g) (hS : B.Term S) (m : ℕ) (turn : Bool) :
    B.Form (fun z => (Format.mk (B := B) (N z) (cap z) d).fight
      (v z) (k z) (s z) (P z) (A z) (p z) (a z) (w z) m turn
        (zs.map (fun g => g z)) (S z)) := by
  induction m generalizing T turn with
  | zero =>
    simp only [fight]
    exact finish_form d hN hcap hv hk hs hP hA hp ha hw hzs hS
  | succ m ih =>
    have hz : ∀ g ∈ liftList (liftList zs) ++ [Prod.fst], B.Term g :=
      List.forall_mem_append.mpr ⟨liftList_terms (liftList_terms hzs), by simp; exact .top⟩
    have rec' := ih hN.lift.lift hcap.lift.lift hv.lift.lift hk.lift.lift hs.lift.lift
      hP.lift.lift hA.lift.lift hp.lift.lift ha.lift.lift hw.lift.lift hz
      (.lift .top) (!turn)
    simp only [List.map_append,List.map_cons,List.map_nil,liftList_map] at rec'
    simp only [fight]
    apply Form.ex
    apply Form.conj (old_form hS.lift .top)
    apply Form.conj
    · simpa only [liftList_map] using
        saved_form d hN.lift hcap.lift .top hp.lift ha.lift hw.lift (liftList_terms hzs)
    apply Form.conj
    · apply Form.imp (.bit turn ha.lift (.const _))
      apply Form.ex
      exact rec'
    · apply Form.imp (.neg (.bit turn ha.lift (.const _)))
      apply Form.all
      exact rec'


/-- Resuming from a stored prefix requires a separate block of number
quantifiers for each possible external prefix length. -/
theorem resume_form (d : ℕ) (hN : B.Term N) (hcap : B.Term cap)
    (hv : B.Term v) (hk : B.Term k) (hs : Record.Terms B s)
    (hP : B.Term P) (hA : B.Term A) (hp : B.Term p) (ha : B.Term a) (hw : B.Term w) :
    B.Form (fun z => ∀ ys : List X, ys.length < d →
      (Format.mk (B := B) (N z) (cap z) d).saved (s z).saves (p z) (a z) (w z) ys →
      (Format.mk (B := B) (N z) (cap z) d).fight (v z) (k z) (s z) (P z) (A z)
        (p z) (a z) (w z) (d - ys.length) (turnAt ys.length) ys (s z).saves) := by
  apply B.all_prefixes d (fun z m ys =>
    (Format.mk (B := B) (N z) (cap z) d).saved (s z).saves (p z) (a z) (w z) ys →
    (Format.mk (B := B) (N z) (cap z) d).fight (v z) (k z) (s z) (P z) (A z)
      (p z) (a z) (w z) (d - m) (turnAt m) ys (s z).saves)
  intro m W _ f hf ys hy
  have hs' : Record.Terms B (s ∘ f) :=
    ⟨hf _ hs.time,hf _ hs.book,hf _ hs.saves,hf _ hs.rows⟩
  exact .imp (saved_form d (hf _ hN) (hf _ hcap) hs'.saves
      (hf _ hp) (hf _ ha) (hf _ hw) hy)
    (fight_form d (hf _ hN) (hf _ hcap) (hf _ hv) (hf _ hk) hs'
      (hf _ hP) (hf _ hA) (hf _ hp) (hf _ ha) (hf _ hw) hy hs'.saves (d-m) (turnAt m))

theorem step_form (d : ℕ) (hN : B.Term N) (hcap : B.Term cap)
    (hv : B.Term v) (hk : B.Term k) (hs : Record.Terms B s) :
    B.Form (fun z => (Format.mk (B := B) (N z) (cap z) d).step (v z) (k z) (s z)) := by
  unfold step
  apply Form.all
  apply Form.ex
  apply Form.conj
  · apply Form.all
    exact fight_form (zs := []) d hN.lift.lift.lift hcap.lift.lift.lift
      hv.lift.lift.lift hk.lift.lift.lift hs.lift.lift.lift
      (.lift (.lift .top)) (.lift .top) (.lift (.lift .top)) (.lift .top) .top
      (by simp) hs.saves.lift.lift.lift d true
  have hn := hN.lift.lift.lift.lift.lift
  have hc := hcap.lift.lift.lift.lift.lift
  have rec' := hs.lift.lift.lift.lift.lift
  apply Form.conj
  · apply Form.all
    apply Form.all
    apply Form.all
    apply Form.imp (ticket_form d hn hc rec'.book (.lift (.lift .top)) (.lift .top))
    exact fight_form (zs := []) d hn hc hv.lift.lift.lift.lift.lift
      hk.lift.lift.lift.lift.lift rec' (.lift (.lift (.lift (.lift .top))))
      (.lift (.lift (.lift .top))) (.lift (.lift .top)) (.lift .top) .top
      (by simp) rec'.saves d true
  · apply Form.all
    apply Form.all
    apply Form.all
    exact resume_form d hn hc hv.lift.lift.lift.lift.lift
      hk.lift.lift.lift.lift.lift rec' (.lift (.lift (.lift (.lift .top))))
      (.lift (.lift (.lift .top))) (.lift (.lift .top)) (.lift .top) .top


/-- The local closure and the initial mark are both numerical predicates. -/
theorem valid_form {K V : T → X} (hN : B.Term N) (hcap : B.Term cap)
    (hK : B.Term K) (hV : B.Term V) (d : ℕ) :
    B.Form (fun z => (Format.mk (B := B) (N z) (cap z) d).valid (K z) (V z)) := by
  unfold valid
  apply Form.conj
  · apply marked_form d hN hcap hV hK
    exact ⟨hK,.const _,.const _,.const _⟩
  apply Form.all
  apply Form.all
  apply Form.all
  apply Form.all
  apply Form.all
  have hn := hN.lift.lift.lift.lift.lift
  have hc := hcap.lift.lift.lift.lift.lift
  have hv := hV.lift.lift.lift.lift.lift
  have hs : Record.Terms B (fun z : X × X × X × X × X × T =>
      ⟨z.2.2.2.1,z.2.2.1,z.2.1,z.1⟩) :=
    ⟨.lift (.lift (.lift .top)),.lift (.lift .top),.lift .top,.top⟩
  apply Form.imp (marked_form d hn hc hv (.next (.lift (.lift (.lift (.lift .top))))) hs)
  exact step_form d hn hc hv (.lift (.lift (.lift (.lift .top)))) hs

end Format

/-- The variable budget predicate is first-order over the host. -/
theorem Binary.q_form (B : Binary R) (d : ℕ) :
    B.Form (fun K : X => ∃ N cap V, K < N ∧ (Format.mk (B := B) N cap d).valid K V) := by
  apply Binary.Form.ex
  apply Binary.Form.ex
  apply Binary.Form.ex
  exact .conj (.lt (.lift (.lift (.lift .input))) (.lift (.lift .top)))
    (Format.valid_form (.lift (.lift .top)) (.lift .top) (.lift (.lift (.lift .input))) .top d)

end Replay.Host
