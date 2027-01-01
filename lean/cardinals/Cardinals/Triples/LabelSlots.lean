module

public import Cardinals.Triples.LabelPool
public import Cardinals.Triples.OnePairOrder

/-!
# Coded labels form slots

We use literal graph keys for actions and literal indices for times.
The gate at a given time checks all representatives of its level.
Consequently a tied time change neither drops a label nor changes its
code. The additional test may vary throughout this construction.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.LabelsPA
open Language IsMapping
open Cardinals.Triples.Selection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]


variable {w a x y z : V} {t : Valid false (graph w) (unit w) (carrier w)}
    {b : Labels (carrier w)}

theorem live_of (hb : b.val = base w) (f : Action t b)
    {x y : Labels (carrier w)} (xy : t.table.le (f.fn x) y) (vy : y ≠ t.table.e) :
    Live w (code w f.length f.code) x y := by
  refine ⟨(action_iff (t := t) hb).mpr ⟨f,rfl⟩,y.property,
    fun e => vy (Subtype.ext e),?_⟩
  rw [eval_action f x]
  exact (t.rep.le _ _).mpr xy

set_option maxHeartbeats 800000 in
theorem fixes_of (f : Action t b) {x : Labels (carrier w)}
    (fix : t.table.Fix f.fn x) : Fixes w (code w f.length f.code) x := by
  intro i hi lt
  let z : Labels (carrier w) := ⟨i,hi⟩
  have low : t.table.lt z x := fun h => lt ((t.rep.le x z).mpr h)
  change level w (zget (code w f.length f.code) z) z
  rw [eval_action f z]
  exact (t.rep.tied (f.fn z) z).mpr (fix z low)

theorem composite_of (f g c : Action t b) (eq : c.fn = g.fn ∘ f.fn) :
    Composite w (code w f.length f.code) (code w g.length g.code)
      (code w c.length c.code) := by
  intro i hi
  rw [lookup t c.allowed.1 hi,lookup t f.allowed.1 hi,
    lookup t g.allowed.1 (closed t f.allowed.1 hi)]
  exact congrArg Subtype.val (congrFun eq ⟨i,hi⟩)

namespace Filter
variable (d : Filter V)

theorem legal_of (h : d.valid w x a) : Legal w (key ⟪x,a⟫) := by
  have e := (d.valid_iff w x a).mp h
  simpa only [Legal,key,pi₁_pair,pi₂_pair] using And.intro e.1 e.2.1

/-- The stage restriction is transparent on precisely the rows needed
for checking a strict future slot or an input with smaller cell top. -/
theorem prior_iff (t : Valid false (graph w) (unit w) (carrier w))
    (aok : Legal w (key ⟪x,a⟫)) (earlier : Earlier w (key ⟪y,z⟫) (key ⟪x,a⟫)) :
    ⟪y,z⟫ ∈ d.prior w x a ↔ d.valid w y z := by
  rw [d.mem_prior]
  exact ⟨And.left,fun h => ⟨h,lower_lt t (d.legal_of h) aok earlier⟩⟩

theorem fields (t : Valid false (graph w) (unit w) (carrier w))
    (h : d.valid w x a) :
    Safe w (d.prior w x a) x a ∧ d.test w (d.prior w x a) x a := by
  have ok := (d.valid_iff w x a).mp h
  have self := (t.2.1 _ ok.1).2.2
  exact ok.2.2.2 x ok.1 ⟨self,self⟩

theorem tied (t : Valid false (graph w) (unit w) (carrier w))
    (h : d.valid w x a) (hy : y ∈ carrier w) (eq : level w x y) : d.valid w y a := by
  have g := (d.valid_iff w x a).mp h
  have same : rank w ⟪x,a⟫ = rank w ⟪y,a⟫ := by
    apply lower_same t (d.legal_of h)
    · simp only [Legal,key,pi₁_pair,pi₂_pair]
      exact ⟨hy,g.2.1⟩
    · simpa only [key,pi₁_pair] using eq
    simp only [key,pi₁_pair,pi₂_pair]
  have ep : d.prior w x a = d.prior w y a := by unfold prior; rw [same]
  rw [d.valid_iff,← ep]
  refine ⟨hy,g.2.1,g.2.2.1,?_⟩
  intro i hi tied
  exact g.2.2.2 i hi ⟨(t.2.2.2 _ g.1 _ hy _ hi).2 eq.1 tied.1,
    (t.2.2.2 _ hi _ hy _ g.1).2 tied.2 eq.2⟩

def system (t : Valid false (graph w) (unit w) (carrier w))
    (hb : b.val = base w) : Slots t b where
  valid := d.valid w
  send n u x y a := jump w (code w n u) x y a
  defined := by
    have := d.valid_def
    apply DefinableRel₃.comp (P := d.valid) <;> infer_instance
  send_defined := by
    apply DefinableFunction₅.comp (F := jump)
    · infer_instance
    · apply DefinableFunction₃.comp (F := code) <;> infer_instance
    all_goals infer_instance
  closed f x y a ha xy vy := by
    by_cases e : leq w y x
    · rw [jump,ite_eq_left e]
      exact d.tied t ha y.property ⟨(t.rep.le x y).mpr (t.table.le_trans (f.grows _) xy),e⟩
    have h := (d.fields t ha).1.1 _ _ (live_of hb f xy vy) e
    exact ((d.mem_prior _ _ _ _ _).mp h).1
  identity x y a _ tie _ := by
    rw [jump,ite_eq_left (show leq w y x from (t.rep.le _ _).mpr tie.2)]
  compose f g c x y z a eq ha xy vy yz vz :=
    (d.fields t ha).1.2.2.2 _ _ _ _ _ (live_of hb f xy vy) (live_of hb g yz vz)
      ((action_iff (t := t) hb).mpr ⟨c,rfl⟩) (composite_of f g c eq)
  fixed f x y a ha fix xy vy :=
    (d.fields t ha).1.2.2.1 _ _ (live_of hb f xy vy) (fixes_of f fix)

end Filter

end Cardinals.Triples.Code.Internal.LabelsPA
end
