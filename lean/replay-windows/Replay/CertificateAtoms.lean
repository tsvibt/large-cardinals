module
public import Replay.Certificate

@[expose] public section

/-! First-order definability of the numerical registration verifier through
the inspection at the end of a play. Horizon, cap, records, policies and
table contents can all be substituted by host arithmetic terms. -/
set_option autoImplicit false
namespace Replay.Host
variable {X V : Type} [Frame X V] [LinearOrder X] {R : Probe X} {B : Binary R}

structure Record.Terms (B : Binary R) (s : V → Record X) : Prop where
  time : B.Term (fun z => (s z).time)
  book : B.Term (fun z => (s z).book)
  saves : B.Term (fun z => (s z).saves)
  rows : B.Term (fun z => (s z).rows)

theorem Record.Terms.lift {s : V → Record X} (h : Record.Terms B s) :
    Record.Terms B (fun z : X × V => s z.2) :=
  ⟨h.time.lift,h.book.lift,h.saves.lift,h.rows.lift⟩

namespace Binary
omit [LinearOrder X] in
def liftList (xs : List (V → X)) : List (X × V → X) :=
  xs.map fun f z => f z.2

theorem liftList_terms {xs : List (V → X)} (h : ∀ g ∈ xs, B.Term g) :
    ∀ g ∈ liftList xs, B.Term g := by
  intro g hg
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
  exact (h f hf).lift

omit [LinearOrder X] [Frame X V] in
@[simp] theorem liftList_map (xs : List (V → X)) (z : X × V) :
    (liftList xs).map (fun g => g z) = xs.map (fun g => g z.2) := by
  simp [liftList,Function.comp_def]

theorem Term.pair {x y : V → X} (hx : B.Term x) (hy : B.Term y) :
    B.Term (fun z => R.pair (x z) (y z)) :=
  .add (.mul (.add hx hy) (.add hx hy)) hx

theorem Term.pack_con {x : V → X} {xs : V → List X}
    (hx : B.Term x) (hxs : B.Term (fun z => R.pack (xs z))) :
    B.Term (fun z => R.pack (x z :: xs z)) :=
  hx.pair hxs

theorem pack_keys_term {n : V → X} {xs : List (V → X)}
    (hn : B.Term n) (hx : ∀ f ∈ xs, B.Term f) :
    B.Term (fun z => R.pack (xs.map (fun f => B.key (f z) (n z)))) := by
  induction xs with
  | nil => exact .const _
  | cons f fs ih =>
    obtain ⟨hf,hfs⟩ := List.forall_mem_cons.mp hx
    exact (hf.key hn).pair (ih hfs)

end Binary
namespace Format
open Binary
variable {N cap v k P A p a w S : V → X} {s : V → Record X} {zs : List (V → X)}

theorem old_form {x y : V → X} (hx : B.Term x) (hy : B.Term y) :
    B.Form (fun z => old R (x z) (y z)) := by
  unfold old
  exact .all (.imp (.bit true hx.lift .top) (.bit true hy.lift .top))

theorem ticket_form (d : ℕ) (_hN : B.Term N) (hcap : B.Term cap)
    {b : V → X} (hb : B.Term b) (hp : B.Term p) (ha : B.Term a) :
    B.Form (fun z => (Format.mk (B := B) (N z) (cap z) d).ticket (b z) (p z) (a z)) :=
  .bit true hb ((hp.key hcap).pair (ha.key hcap))

theorem saved_form (d : ℕ) (hN : B.Term N) (hcap : B.Term cap)
    (hS : B.Term S) (hp : B.Term p) (ha : B.Term a) (hw : B.Term w)
    (hzs : ∀ f ∈ zs, B.Term f) :
    B.Form (fun z => (Format.mk (B := B) (N z) (cap z) d).saved
      (S z) (p z) (a z) (w z) (zs.map (fun g => g z))) := by
  simp only [saved,List.length_map,List.map_map,Function.comp_def]
  exact .bit true hS ((Term.const _).pair ((hp.key hcap).pair ((ha.key hcap).pair
    ((hw.key hN).pair (pack_keys_term hN hzs)))))

theorem row_form (d : ℕ) (hN : B.Term N) (_hcap : B.Term cap)
    {r u : V → X} (hr : B.Term r) (ha : B.Term a) (hu : B.Term u) :
    B.Form (fun z => (Format.mk (B := B) (N z) (cap z) d).row (r z) (a z) (u z)) :=
  .bit true hr ((ha.key (.const _)).pair (hu.key hN))

theorem marked_form (d : ℕ) (hN : B.Term N) (hcap : B.Term cap)
    (hv : B.Term v) (hk : B.Term k) (hs : Record.Terms B s) :
    B.Form (fun z => (Format.mk (B := B) (N z) (cap z) d).marked (v z) (k z) (s z)) :=
  .bit true hv (hN.pair (hcap.pair (hk.pair (hs.time.pair
    (hs.book.pair (hs.saves.pair (hs.rows.pair (.const _))))))))

theorem flash_form {u m t : V → X} (hu : B.Term u) (hm : B.Term m) (ht : B.Term t) :
    B.Form (fun z => Lower.Flash R.digit (u z) (m z) (t z)) := by
  simp only [Lower.Flash,← not_lt]
  exact .ex (.conj (.neg (.lt .top hm.lift)) (.conj (.lt .top ht.lift) (.bit true hu.lift .top)))

theorem inspect_form (d : ℕ) (hN : B.Term N) (hcap : B.Term cap)
    {t : V → X} (hs : Record.Terms B s) (ht : B.Term t) :
    B.Form (fun z => (Format.mk (B := B) (N z) (cap z) d).inspect (s z) (t z)) := by
  simp only [inspect,← not_lt,iff_iff_implies_and_implies]
  apply Form.conj (.lt hs.time ht)
  apply Form.conj (.neg (.lt hN ht))
  apply Form.all
  apply Form.all
  apply Form.imp (row_form d hN.lift.lift hcap.lift.lift hs.rows.lift.lift (.lift .top) .top)
  have fl := flash_form .top hs.time.lift.lift ht.lift.lift
  exact .conj (.imp fl (.bit true (.lift .top) (.const _)))
    (.imp (.bit true (.lift .top) (.const _)) fl)

/-- No case analysis on an unbounded code is needed. The strategy side is
a single bit, and each fixed side produces a first-order expression. -/
theorem split_bit_form (ha : B.Term a) (D : Bool → V → Prop)
    (hf : ∀ b, B.Form (D b)) : B.Form (fun z => D (R.digit (a z) R.ops.base) z) := by
  have eq : (fun z => D (R.digit (a z) R.ops.base) z) =
      (fun z => (R.digit (a z) R.ops.base = true → D true z) ∧
        (R.digit (a z) R.ops.base = false → D false z)) := by
    funext z
    cases h : R.digit (a z) R.ops.base <;> simp
  rw [eq]
  exact .conj (.imp (.bit true ha (.const _)) (hf true))
    (.imp (.bit false ha (.const _)) (hf false))

theorem output_form (d : ℕ) (hN : B.Term N) (_hcap : B.Term cap)
    {y u : V → X} (hp : B.Term p) (ha : B.Term a) (hw : B.Term w)
    (hzs : ∀ g ∈ zs, B.Term g) (hy : B.Term y) (hu : B.Term u) :
    B.Form (fun z => (Format.mk (B := B) (N z) (cap z) d).output
      (p z) (a z) (w z) (zs.map (fun g => g z)) (y z) (u z)) := by
  unfold output
  refine split_bit_form ha (fun b z =>
    (∀ j, j < N z → R.digit (y z) j = B.move b (a z) (w z) j) ∧
    ∀ j, j < N z → R.digit (u z) j = R.digit (p z)
      (B.index j ((if b then y z else w z) :: (if b then w z else y z) ::
        zs.map (fun g => g z)))) ?_
  intro b
  apply Form.conj
  · apply Form.all
    apply Form.imp (.lt .top hN.lift)
    unfold move
    apply Form.same hy.lift ha.lift .top
    apply Term.key hw.lift
    cases b
    · exact .next .top
    · exact .top
  · apply Form.all
    apply Form.imp (.lt .top hN.lift)
    apply Form.same hu.lift hp.lift .top
    let x₁ := fun z : X × V => if b then y z.2 else w z.2
    let x₂ := fun z : X × V => if b then w z.2 else y z.2
    have h₁ : B.Term x₁ := by cases b; exact hw.lift; exact hy.lift
    have h₂ : B.Term x₂ := by cases b; exact hy.lift; exact hw.lift
    have terms : ∀ f ∈ x₁ :: x₂ :: liftList zs, B.Term f :=
      List.forall_mem_cons.mpr ⟨h₁,List.forall_mem_cons.mpr ⟨h₂,liftList_terms hzs⟩⟩
    simpa only [List.map_cons,liftList_map] using
      B.index_term (fun z => z.1) _ .top terms

/-- The terminal check still allows the format, residual prefix, fresh
ticket, original ticket and ledger to vary as functions of the assignment. -/
theorem finish_form (d : ℕ) (hN : B.Term N) (hcap : B.Term cap)
    (hv : B.Term v) (hk : B.Term k) (hs : Record.Terms B s)
    (hP : B.Term P) (hA : B.Term A) (hp : B.Term p) (ha : B.Term a) (hw : B.Term w)
    (hzs : ∀ g ∈ zs, B.Term g) (hS : B.Term S) :
    B.Form (fun z => (Format.mk (B := B) (N z) (cap z) d).finish
      (v z) (k z) (s z) (P z) (A z) (p z) (a z) (w z) (zs.map (fun g => g z)) (S z)) := by
  unfold finish
  apply Form.all
  apply Form.all
  apply Form.imp
  · simpa only [liftList_map] using
      output_form d hN.lift.lift hcap.lift.lift hp.lift.lift ha.lift.lift hw.lift.lift
        (liftList_terms (liftList_terms hzs)) (.lift .top) .top
  apply Form.ex
  apply Form.ex
  apply Form.ex
  have hn := hN.lift.lift.lift.lift.lift
  have hc := hcap.lift.lift.lift.lift.lift
  have rec' := hs.lift.lift.lift.lift.lift
  apply Form.conj (inspect_form d hn hc rec' (.lift (.lift .top)))
  apply Form.conj (old_form rec'.book (.lift .top))
  apply Form.conj (ticket_form d hn hc (.lift .top)
    hP.lift.lift.lift.lift.lift hA.lift.lift.lift.lift.lift)
  apply Form.conj (old_form rec'.rows .top)
  apply Form.conj (row_form d hn hc .top ha.lift.lift.lift.lift.lift
    (.lift (.lift (.lift .top))))
  apply marked_form d hn hc hv.lift.lift.lift.lift.lift hk.lift.lift.lift.lift.lift
  exact ⟨.lift (.lift .top),.lift .top,hS.lift.lift.lift.lift.lift,.top⟩

end Format
end Replay.Host
