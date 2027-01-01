module

public import Cardinals.Triples.InternalCompression

/-!
# Admissible actions, slots and rank tests

The admissible actions are internal words fixing the base through its
original last coordinate b. A test uses a coded column and a coded tuple
of old parameters. Slot composition and extension are an explicit interface
to the label construction. Ranks are numbers in the PA model.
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

/-- The admissibility test includes the base endpoint itself. -/
def Allowed (_t : Valid q g e s) (b : Labels s) (n w : V) : Prop :=
  ValidWord s w n ∧ ∀ x ∈ s, cmp q g e x b → ties q g e (run n g w x) x

instance allowed_arith (t : Valid q g e s) (b : Labels s) : ℒₒᵣ-relation (Allowed t b) := by
  unfold Allowed
  apply Definable.and
  · apply DefinableRel₃.comp (P := ValidWord) <;> infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
  apply Definable.imp
  · apply DefinableRel₄.comp (P := cmp q) <;> infer_instance
  apply DefinableRel₄.comp (P := ties q)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₄.comp (F := run) <;> infer_instance
  · infer_instance

structure Action (t : Valid q g e s) (b : Labels s) where
  length : V
  code : V
  allowed : Allowed t b length code

namespace Action

def fn (f : Action t b) := act t f.allowed.1

theorem map (f : Action t b) : t.table.End f.fn := act_end t f.allowed.1

theorem fixed (f : Action t b) (x : Labels s) (hx : t.table.le x b) :
    t.table.tie (f.fn x) x :=
  (t.rep.tied (f.fn x) x).mp (f.allowed.2 _ x.property ((t.rep.le x b).mpr hx))

theorem grows (f : Action t b) (x : Labels s) : t.table.le x (f.fn x) :=
  extensive t f.allowed.1 x

def of_fixed (u : ValidWord s w n)
    (fixed : ∀ x, t.table.le x b → t.table.tie (act t u x) x) : Action t b :=
  ⟨n,w,u,fun x hx k =>
    (t.rep.tied (act t u ⟨x,hx⟩) ⟨x,hx⟩).mpr (fixed _ ((t.rep.le ⟨x,hx⟩ b).mp k))⟩

def of_fix (u : ValidWord s w n) (fixed : t.table.Fix (act t u) x)
    (lt : t.table.lt b x) : Action t b :=
  of_fixed u (fun _ hx => fixed _ (t.table.lt_of_le_of_lt hx lt))

def unit (t : Valid q g e s) (b : Labels s) : Action t b :=
  ⟨0,0,by simp [Allowed,ValidWord,ties]; exact fun x hx _ =>
    (t.2.1 x hx).2.2⟩

@[simp] theorem unit_apply (t : Valid q g e s) (b x : Labels s) :
    (unit t b).fn x = x := Subtype.ext (run_zero g 0 x)

theorem unit_fn (t : Valid q g e s) (b : Labels s) : (unit t b).fn = id :=
  funext (unit_apply t b)

theorem compose (f d : Action t b) : ∃ j : Action t b, j.fn = d.fn ∘ f.fn := by
  obtain ⟨v,r,eq⟩ := comp t f.allowed.1 d.allowed.1
  have fixed (x) (hx : t.table.le x b) : t.table.tie (act t r x) x := by
    rw [eq]
    exact t.table.tie_trans (d.map.tie (f.fixed _ hx)) (d.fixed _ hx)
  exact ⟨of_fixed r fixed,eq⟩

/-- Prefixes are compared up to level ties, including the final coordinate. -/
def Sends (f : Action t b) (r S U : V) : Prop :=
  ∀ j ≤ r, t.table.tie (f.fn (point t S j)) (point t U j)

theorem Sends.mono {f : Action t b} (h : f.Sends r S U) (ir : i ≤ r) :
    f.Sends i S U := fun _ ji => h _ (ji.trans ir)

theorem Sends.comp {f d c : Action t b} (hf : f.Sends r S U) (hd : d.Sends r U W)
    (eq : c.fn = d.fn ∘ f.fn) : c.Sends r S W := by
  intro j hj
  rw [eq]
  exact t.table.tie_trans (d.map.tie (hf j hj)) (hd j hj)

theorem Sends.live {f : Action t b} (hf : f.Sends r S U) (c : Column t r U) :
    f.fn (point t S r) ≠ t.table.e := t.table.tie_ne (hf r le_rfl) c.visible

theorem image (f : Action t b) (c : Column t r S) (live : f.fn (point t S r) ≠ t.table.e) :
    ∃ U, Column t r U ∧ f.Sends r S U := by
  obtain ⟨U,hU⟩ := c.exists_image f.allowed.1
  refine ⟨U,c.image f.allowed.1 hU live,?_⟩
  intro j hj
  rw [hU j hj]
  exact t.table.tie_refl _

end Action

/-- A tuple code at a visible time has slots for moving by an admissible
action and then extending to any visible time at least as large as its image.
The laws are needed only on admitted codes. The tuple can contain several
parameters, including none. -/
structure Slots (t : Valid q g e s) (b : Labels s) where
  valid : V → V → Prop
  send : V → V → V → V → V → V
  defined : ℒₒᵣ-relation valid
  send_defined : Language.DefinableFunction₅ ℒₒᵣ send
  closed : ∀ (f : Action t b) (x y : Labels s) a, valid x a →
    t.table.le (f.fn x) y → y ≠ t.table.e → valid y (send f.length f.code x y a)
  identity : ∀ (x y : Labels s) a, valid x a → t.table.tie x y → y ≠ t.table.e →
    send 0 0 x y a = a
  compose : ∀ (f d c : Action t b) (x y z : Labels s) a,
    c.fn = d.fn ∘ f.fn → valid x a → t.table.le (f.fn x) y → y ≠ t.table.e →
    t.table.le (d.fn y) z → z ≠ t.table.e →
    send d.length d.code y z (send f.length f.code x y a) = send c.length c.code x z a
  fixed : ∀ (f : Action t b) (x y : Labels s) a, valid x a →
    t.table.Fix f.fn x → t.table.le (f.fn x) y → y ≠ t.table.e →
    send f.length f.code x y a = send 0 0 x y a

namespace Slots
variable (L : Slots t b)

def push (f : Action t b) (x y : Labels s) (a : V) : V := L.send f.length f.code x y a

def extend (x y : Labels s) (a : V) : V := L.push (.unit t b) x y a

theorem push_valid (f : Action t b) (ha : L.valid x a) (hy : t.table.le (f.fn x) y)
    (vis : y ≠ t.table.e) : L.valid y (L.push f x y a) := L.closed f x y a ha hy vis

theorem extend_valid (ha : L.valid x a) (hy : t.table.le x y) (vis : y ≠ t.table.e) :
    L.valid y (L.extend x y a) := L.push_valid _ ha (by simpa using hy) vis

theorem extend_tied (ha : L.valid x a) (xy : t.table.tie x y) (vis : y ≠ t.table.e) :
    L.extend x y a = a := L.identity x y a ha xy vis

theorem push_extend (f : Action t b) (ha : L.valid x a)
    (xy : t.table.le x y) (vy : y ≠ t.table.e) (yz : t.table.le (f.fn y) z)
    (vz : z ≠ t.table.e) :
    L.push f y z (L.extend x y a) = L.push f x z a :=
  L.compose (.unit t b) f f x y z a (by rw [Action.unit_fn, Function.comp_id])
    ha (by simpa using xy) vy yz vz

theorem extend_push (f : Action t b) (ha : L.valid x a)
    (xy : t.table.le (f.fn x) y) (vy : y ≠ t.table.e) (yz : t.table.le y z)
    (vz : z ≠ t.table.e) :
    L.extend y z (L.push f x y a) = L.push f x z a :=
  L.compose f (.unit t b) f x y z a (by rw [Action.unit_fn, Function.id_comp])
    ha xy vy (by simpa using yz) vz

theorem push_tied (f : Action t b) (ha : L.valid x a)
    (xy : t.table.le (f.fn x) y) (vy : y ≠ t.table.e) (yz : t.table.tie y z)
    (vz : z ≠ t.table.e) : L.push f x y a = L.push f x z a :=
  (L.extend_tied (L.push_valid f ha xy vy) yz vz).symm.trans
    (L.extend_push f ha xy vy yz.1 vz)

theorem push_fixed (f : Action t b) (ha : L.valid x a)
    (fix : t.table.Fix f.fn x) (xy : t.table.le (f.fn x) y) (vy : y ≠ t.table.e) :
    L.push f x y a = L.extend x y a := L.fixed f x y a ha fix xy vy

end Slots

/-- A last-coordinate enlargement. At rank zero this changes the time. -/
structure Raised (t : Valid q g e s) (r S U : V) : Prop where
  earlier : ∀ j < r, t.table.tie (point t S j) (point t U j)
  last : t.table.le (point t S r) (point t U r)

theorem Raised.mono (p : Raised t r S U) (ir : i ≤ r) :
    t.table.le (point t S i) (point t U i) := by
  rcases ir.lt_or_eq with lt | rfl
  · exact (p.earlier _ lt).1
  · exact p.last

/-- A rank test has both covariance and persistence under enlargement of
the last coordinate. The two conditions include height-zero prefixes. -/
structure RankTest (L : Slots t b) (r : V) where
  holds : V → V → Prop
  defined : ℒₒᵣ-relation holds
  image : ∀ {S U a}, Column t r S → Column t r U → L.valid (point t S 0) a →
    ∀ f : Action t b, f.Sends r S U → holds S a →
    holds U (L.push f (point t S 0) (point t U 0) a)
  grow : ∀ {S U a}, Column t r S → Column t r U → L.valid (point t S 0) a →
    Raised t r S U → holds S a → holds U (L.extend (point t S 0) (point t U 0) a)

theorem Column.start (c : Column t h S) : point t S 0 ≠ t.table.e :=
  (c.truncate zero_le).visible

variable {L : Slots t b}

theorem RankTest.agree (A : RankTest L r) (c : Column t r S) (d : Column t r U)
    (ha : L.valid (point t S 0) a) (eq : ∀ j ≤ r, t.table.tie (point t S j) (point t U j))
    (v : A.holds S a) : A.holds U a := by
  have w := A.grow c d ha ⟨fun j lt => eq j lt.le, (eq _ le_rfl).1⟩ v
  rwa [L.extend_tied ha (eq 0 zero_le) d.start] at w

/-- Pass a test along an edge even if the source endpoint at rank r has
been changed to any value below the start of the target column. -/
theorem RankTest.pass_endpoint (A : RankTest L r) (edge : Edge t h S U)
    (rh : r ≤ h) (base : t.table.lt b (point t S 0))
    (c : Column t r X) (same : ∀ j < r, t.table.tie (point t X j) (point t S j))
    (bound : t.table.lt (point t X r) (point t U 0))
    (ha : L.valid (point t X 0) a) (v : A.holds X a) :
    A.holds U (L.extend (point t X 0) (point t U 0) a) := by
  have d := edge.target.truncate rh
  rcases (show 0 ≤ r from zero_le).eq_or_lt with rfl | pos
  · exact A.grow c d ha ⟨by simp,t.table.le_of_lt bound⟩ v
  obtain ⟨i,eq⟩ := le_iff_exists_add.mp (lt_iff_succ_le.mp pos)
  have er : r = i+1 := by simpa [add_comm] using eq
  have ir : i < r := by rw [er]; exact lt_add_one _
  obtain ⟨n,w,u,fix,match',cap⟩ := edge.at_pos ir rh
  let f : Action t b := .of_fix u fix base
  have mid : t.table.le (f.fn (point t U 0)) (point t U r) :=
    t.table.le_trans (f.map.le (d.mono zero_le ir.le)) cap
  have small := t.table.tie_ne_of_le mid d.visible
  have low := f.map.strict bound small
  obtain ⟨Y,image,push⟩ := f.image c (t.table.ne_of_lt low)
  have raised : Raised t r Y U := by
    refine ⟨?_, t.table.le_trans (push _ le_rfl).2
      (t.table.le_trans (t.table.le_of_lt low) mid)⟩
    intro j jr
    have ji := lt_succ_iff_le.mp (er ▸ jr : j < i+1)
    exact t.table.tie_trans (t.table.tie_symm (push j jr.le))
      (t.table.tie_trans (f.map.tie (same j jr)) (match' j ji))
  have fy := (push 0 zero_le).1
  have valid := L.push_valid f ha fy image.start
  have final := A.grow image d valid raised (A.image c image ha f push v)
  rw [L.extend_push f ha fy image.start (raised.mono zero_le) d.start] at final
  have fixed : t.table.Fix f.fn (point t X 0) := fix.mono (same 0 pos).1
  rwa [L.push_fixed f ha fixed (t.table.le_trans fy (raised.mono zero_le)) d.start] at final

theorem RankTest.pass (A : RankTest L r) (edge : Edge t h S U)
    (rh : r ≤ h) (base : t.table.lt b (point t S 0))
    (ha : L.valid (point t S 0) a) (v : A.holds S a) :
    A.holds U (L.extend (point t S 0) (point t U 0) a) :=
  A.pass_endpoint edge rh base (edge.source.truncate rh) (fun _ _ => t.table.tie_refl _)
    (edge.sep rh zero_le) ha v

theorem RankTest.pass_chain (A : RankTest L r) (chain : Chain t h l S U)
    (rh : r ≤ h) (base : t.table.lt b (point t S 0))
    (ha : L.valid (point t S 0) a) (v : A.holds S a) :
    A.holds U (L.extend (point t S 0) (point t U 0) a) := by
  obtain ⟨C,p,rfl,rfl⟩ := chain
  rcases (show 0 ≤ l from zero_le).eq_or_lt with rfl | pos
  · rw [L.extend_tied ha (t.table.tie_refl _) (p.1 _ le_rfl).start]
    exact v
  · exact A.pass (p.2 _ _ pos le_rfl) rh base ha v

end Cardinals.Triples.Code.Internal
end
