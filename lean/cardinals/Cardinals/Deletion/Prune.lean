module

public import Cardinals.Deletion.Jumps

/-! squares.md, "Reference statement and pruning". Activate *all*
strict-critical labels once both parameters are present. Their products
are automatically activated by the very same point closure. -/

@[expose] public section

namespace Cardinals.Deletion.System

variable (J : System) (M : Nat → Prop)

inductive Keep : Nat → Prop where
  | mark {x} : M x → Keep x
  | eval {f i} : J.label f → J.c f < J.A f → Keep (J.c f) → Keep (J.A f) →
      Keep i → i ≤ J.A f → Keep (J.act f i)

def cut : System := { J with
  point := J.Keep M
  label := fun f => J.label f ∧ J.c f < J.A f ∧ J.Keep M (J.c f) ∧ J.Keep M (J.A f) }

def Invariant (C : Nat → Nat) : Prop :=
  ∀ f, J.label f → ∀ i, J.Input f i → C (J.act f i) = C i

def Separates (C : Nat → Nat) : Prop :=
  ∀ x y, M x → M y → C x = C y → x = y

variable {J M} {C : Nat → Nat} {x y f : Nat}

theorem Jump.extensive (F : J.Jump f) (hx : J.Input f x) : x ≤ J.act f x := by
  by_cases h : x < J.c f
  · exact Nat.le_of_eq (F.fix x hx.1 h).symm
  have a := F.leap
  have b := hx.2
  by_cases e : x = J.c f
  · subst x; omega
  have := F.strict _ _ F.crit hx (by omega)
  omega

theorem Keep.original (L : J.Laws) (sub : ∀ i, M i → J.point i)
    (h : J.Keep M x) : J.point x := by
  induction h with
  | mark a => exact sub _ a
  | eval hf _ _ _ _ hi _ _ ih => exact (L.jump _ hf).closed _ ⟨ih, hi⟩

theorem cut_laws (L : J.Laws) (sub : ∀ i, M i → J.point i) : (J.cut M).Laws := by
  have lift : ∀ {g i}, (J.cut M).Input g i → J.Input g i :=
    fun h => ⟨Keep.original L sub h.1, h.2⟩
  have elig : ∀ {g r}, (J.cut M).Eligible g r → J.Eligible g r :=
    fun h => ⟨h.1.1, h.2.1.1, h.2.2⟩
  refine ⟨?_, ?_, ?_, fun _ _ _ h k => L.inj _ _ _ (elig h) (elig k),
    fun _ _ h => L.low _ _ (elig h), fun _ _ _ h k => L.dist _ _ _ (elig h) (elig k)⟩
  · obtain ⟨N, p, l⟩ := L.finite
    exact ⟨N, fun _ h => p _ (Keep.original L sub h), fun _ h => l _ h.1⟩
  · rintro g ⟨hg, lt, c, a⟩
    have G := L.jump g hg
    exact ⟨⟨c, G.crit.2⟩, a, G.top,
      fun _ h => Keep.eval hg lt c a h.1 h.2,
      fun _ _ h k => G.strict _ _ (lift h) (lift k),
      fun _ h => G.fix _ (Keep.original L sub h), G.leap⟩
  · intro g r e
    have H := L.copy g r (elig e)
    have bound := (elig e).2.2
    refine ⟨?_, H.crit, H.last, H.top, fun _ h => H.square _ (lift h)⟩
    obtain ⟨⟨hg, lg, cg, ag⟩, ⟨hr, lr, cr, ar⟩, _⟩ := e
    have R := L.jump r hr
    have a := Nat.le_of_lt (Nat.lt_trans R.up bound)
    have b := Nat.le_trans R.crit.2 a
    change J.label (J.mul g r) ∧ J.c (J.mul g r) < J.A (J.mul g r) ∧
      J.Keep M (J.c (J.mul g r)) ∧ J.Keep M (J.A (J.mul g r))
    rw [H.crit, H.last]
    exact ⟨H.label, (L.jump _ hg).strict _ _ ⟨R.crit.1, b⟩ ⟨R.last, a⟩ lr,
      Keep.eval hg lg cg ag cr b, Keep.eval hg lg cg ag ar a⟩

theorem Keep.descend (L : J.Laws) (sub : ∀ i, M i → J.point i)
    (h : J.Keep M x) : ∃ b, M b ∧ (J.cut M).Path x b := by
  induction h with
  | mark a => exact ⟨_, a, .refl _⟩
  | @eval g i hg lt c a hi le _ _ ih =>
    obtain ⟨b, mb, path⟩ := ih
    refine ⟨b, mb, ?_⟩
    have hle := (L.jump g hg).extensive ⟨hi.original L sub, le⟩
    by_cases eq : J.act g i = i
    · rw [eq]; exact path
    exact .step ⟨by omega, g, ⟨hg, lt, c, a⟩, ⟨hi, le⟩, rfl⟩ path

theorem Path.measure (I : J.Invariant C) (p : J.Path x y) : y ≤ x ∧ C x = C y := by
  induction p with
  | refl => exact ⟨Nat.le_refl _, rfl⟩
  | step h _ ih =>
    obtain ⟨lt, g, hg, hi, eq⟩ := h
    exact ⟨Nat.le_trans ih.1 (Nat.le_of_lt lt),
      (congrArg C eq.symm).trans ((I g hg _ hi).trans ih.2)⟩

theorem cut_invariant (L : J.Laws) (sub : ∀ i, M i → J.point i)
    (I : J.Invariant C) : (J.cut M).Invariant C :=
  fun _ h _ hi => I _ h.1 _ ⟨Keep.original L sub hi.1, hi.2⟩

theorem cut_roots (L : J.Laws) (sub : ∀ i, M i → J.point i)
    (I : J.Invariant C) (sep : Separates M C) : (J.cut M).Root = M := by
  have K := cut_invariant L sub I
  funext i
  apply propext
  constructor
  · intro h
    obtain ⟨b, mb, p⟩ := Keep.descend L sub h.1
    cases p with
    | refl => exact mb
    | step u _ => exact False.elim (h.2 _ u)
  · intro mi
    refine ⟨Keep.mark mi, fun j u => ?_⟩
    obtain ⟨g, hg, hj, _⟩ := u.2
    obtain ⟨b, mb, p⟩ := Keep.descend L sub hj.1
    have eq := sep i b mi mb ((Path.step u p).measure K).2
    have := (p.measure K).1
    have := u.1
    omega

theorem prune {n : Nat} (L : J.Laws) (sub : ∀ i, M i → J.point i)
    (I : J.Invariant C) (sep : Separates M C) (many : Many n M) (s : J.Supply M) :
    (J.cut M).Witness n ∧ (J.cut M).Root = M ∧
      ∀ g, (J.cut M).label g → (J.cut M).c g < (J.cut M).A g := by
  have roots := cut_roots L sub I sep
  have K := cut_invariant L sub I
  refine ⟨⟨cut_laws L sub, ?_, roots.symm ▸ many, ?_⟩, roots, fun _ h => h.2.1⟩
  · intro i hi
    obtain ⟨b, mb, p⟩ := Keep.descend L sub hi
    rw [roots]
    exact ⟨b, mb, p, fun t mt q =>
      sep t b mt mb ((q.measure K).2.symm.trans (p.measure K).2)⟩
  · rw [roots]
    intro b t pair a ha lt
    obtain ⟨g, hg, c, d, top⟩ := s b t pair a (Keep.original L sub ha) lt
    refine ⟨g, ⟨hg, ?_, ?_, ?_⟩, c, d, top⟩
    · rw [c, d]; exact lt
    · rw [c]; exact ha
    · rw [d]; exact Keep.mark pair.1

end Cardinals.Deletion.System
