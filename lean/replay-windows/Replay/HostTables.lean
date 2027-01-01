module
public import Replay.HostDecode
public import Replay.Tabulate

@[expose] public section

/-! Registration using actual numbers as table codes, public strategies
and words. Both the reply and the table output are host numbers even
at a nonstandard horizon. -/
set_option autoImplicit false
namespace Replay.Host.Binary
open Lower Product.Family
noncomputable section
variable {X : Type}

/-- Host table addresses always contain exactly d tail words. -/
def normalize (R : Probe X) (d : ℕ) (zs : List X) : List X :=
  List.ofFn fun i : Fin d => zs.getD i.val R.ops.base

@[simp] theorem normalize_length (R : Probe X) (d : ℕ) (zs : List X) :
    (normalize R d zs).length = d := by simp [normalize]

@[simp] theorem normalize_exact (R : Probe X) (d : ℕ) (zs : List X) (h : zs.length = d) :
    normalize R d zs = zs := by
  apply List.ext_getElem (by simp [h])
  intro i _ hi
  simp [normalize,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

variable [LinearOrder X] {R : Probe X} (B : Binary R)

theorem output_exists (ind : B.Induction) (h : R.Laws) (N p : X) (xs : List X) :
    ∃ v, ∀ t, t < N → R.digit v t = R.digit p (B.index t xs) := by
  apply written ind h _ _ N
  refine .ex (p := fun v k => ∀ t, t < k → R.digit v t = R.digit p (B.index t xs))
    (.all (p := fun t (z : X × X) => t < z.2 → R.digit z.1 t = R.digit p (B.index t xs))
      (.imp (.lt .top (.lift (.lift .input)))
        (.same (.lift .top) (.const p) .top ?_)))
  exact B.index_const xs _ .top

def launch (ind : B.Induction) (h : R.Laws) (N : X) (d : ℕ) : Launch X X X :=
  fun p a w =>
    let b := R.digit a R.ops.base
    let v := (answer ind h b a w N).choose
    ⟨b,true,d,fun zs => (B.output_exists ind h N p
      ((if b then v else w) :: (if b then w else v) :: normalize R d zs)).choose⟩

theorem launch_spec (ind : B.Induction) (h : R.Laws) (N : X) (d : ℕ) (p a w : X) :
    let b := R.digit a R.ops.base
    let J := B.launch ind h N d p a w
    J.left = d ∧ J.turn = true ∧ J.side = b ∧
      ∃ v, (∀ j, j < N → R.digit v j = B.move b a w j) ∧
        ∀ zs j, j < N → R.digit (J.out zs) j =
          R.digit p (B.index j ((if b then v else w) :: (if b then w else v) :: normalize R d zs)) := by
  let b := R.digit a R.ops.base
  let v := (answer ind h b a w N).choose
  exact ⟨rfl,rfl,rfl,v,(answer ind h b a w N).choose_spec,
    fun zs => (B.output_exists ind h N p
      ((if b then v else w) :: (if b then w else v) :: normalize R d zs)).choose_spec⟩

/-- The physical order is x, y, zs. The matrix reads its bound variables
first, so its environment is zs, x, y, followed by the fixed parameters. -/
def slots {Y : Type} (xs ps : List Y) : List Y := xs.drop 2 ++ xs.take 2 ++ ps

theorem slots_map {Y Z : Type} (f : Y → Z) (xs ps : List Y) :
    (slots xs ps).map f = slots (xs.map f) (ps.map f) := by
  simp [slots,List.map_drop,List.map_take]

theorem slots_agree (xs ys ps : List X) (hl : xs.length = ys.length)
    {t : X} (he : ∀ i j, j ≤ t →
      R.digit (xs.getD i R.ops.base) j = R.digit (ys.getD i R.ops.base) j) :
    ∀ i j, j ≤ t → R.digit ((slots xs ps).getD i R.ops.base) j =
      R.digit ((slots ys ps).getD i R.ops.base) j := by
  intro i j hj
  let f := fun x => R.digit x j
  have ef : xs.map f = ys.map f := by
    apply List.ext_getElem (by simp [hl])
    intro k hk hk'
    have hx : k < xs.length := by simpa using hk
    have hy : k < ys.length := by simpa using hk'
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hx,
      List.getElem?_eq_getElem hy,List.getElem_map,Option.getD_some] using he k j hj
  change f _ = f _
  rw [← getD_map f,← getD_map f,slots_map,slots_map,ef]

theorem slots_term {V : Type} [Frame X V] (xs : List (V → X)) (ps : List X)
    (hx : ∀ f ∈ xs, B.Term f) (i : ℕ) :
    B.Term (fun z => (slots (xs.map (fun f => f z)) ps).getD i R.ops.base) := by
  let fs : List (V → X) := slots xs (ps.map (fun c _ => c))
  have hf (f) (h : f ∈ fs) : B.Term f := by
    simp only [fs,slots,List.mem_append,List.mem_map] at h
    rcases h with (h|h)|⟨c,_,rfl⟩
    · exact hx _ (List.mem_of_mem_drop h)
    · exact hx _ (List.mem_of_mem_take h)
    · exact .const _
  have he (z : V) : fs.map (fun f => f z) = slots (xs.map (fun f => f z)) ps := by
    simp [fs,slots_map,Function.comp_def]
  simp only [← he]
  exact B.getD_term fs hf i

/-- A definable causal label gives a single table shared by every public
strategy, opponent input and replay continuation. -/
theorem launch_table (ind : B.Induction) (h : R.Laws) (pair : R.Pairing)
    (N : X) (d : ℕ) (D : X → List X → Prop)
    (hc : ∀ t xs ys, xs.length = d+2 → ys.length = d+2 →
      (∀ i j, j ≤ t → R.digit (xs.getD i R.ops.base) j = R.digit (ys.getD i R.ops.base) j) →
        (D t xs ↔ D t ys))
    (hd : ∀ {V : Type} [Frame X V] (t : V → X) (xs : List (V → X)), B.Term t →
      (∀ g ∈ xs, B.Term g) → B.Form (fun z => D (t z) (xs.map (fun g => g z)))) :
    ∃ p, ∀ a w, let b := R.digit a R.ops.base
                let J := B.launch ind h N d p a w
                J.left = d ∧ J.turn = true ∧ J.side = b ∧
                  ∃ v, (∀ j, j < N → R.digit v j = B.move b a w j) ∧
                    ∀ zs j, j < N → (R.digit (J.out zs) j = true ↔
                      D j ((if b then v else w) :: (if b then w else v) :: normalize R d zs)) := by
  obtain ⟨p,hp⟩ := B.tabulate ind h pair N (d+2) D hc hd
  refine ⟨p,fun a w => ?_⟩
  obtain ⟨hl,ht,hb,v,hv,ho⟩ := B.launch_spec ind h N d p a w
  refine ⟨hl,ht,hb,v,hv,fun zs j hj => ?_⟩
  rw [ho zs j hj]
  exact hp j hj _ (by simp)

/-- The ordinary matrix compiler now registers a host number, evaluated
by the same lookup rule as arbitrary tables. -/
theorem matrix_table (ind : B.Induction) (h : R.Laws) (pair : R.Pairing)
    (N : X) (d : ℕ) (T : TestMatrix) (ps : List X) :
    ∃ p, ∀ a w, let b := R.digit a R.ops.base
                let J := B.launch ind h N d p a w
                J.left = d ∧ J.turn = true ∧ J.side = b ∧
                  ∃ v, (∀ j, j < N → R.digit v j = B.move b a w j) ∧
                    ∀ zs : List X, zs.length = d → ∀ j, j < N → (R.digit (J.out zs) j = true ↔
                      T.eval (R.observe j) R.ops.base
                        (zs ++ (if b then v else w) :: (if b then w else v) :: ps)) := by
  let D := fun j xs => T.eval (R.observe j) R.ops.base (slots xs ps)
  have tab := B.launch_table ind h pair N d D
    (fun _ xs ys hx hy he =>
      B.matrix_causal (first_one ind h) T (slots_agree xs ys ps (hx.trans hy.symm) he))
    (fun _ xs ht hx =>
      B.test_form ht T (fun z => slots (xs.map (fun g => g z)) ps) (B.slots_term xs ps hx))
  obtain ⟨p,hp⟩ := tab
  refine ⟨p,fun a w => ?_⟩
  obtain ⟨hl,ht,hb,v,hv,ho⟩ := hp a w
  refine ⟨hl,ht,hb,v,hv,fun zs hz j hj => ?_⟩
  simpa only [D,slots,normalize_exact R d zs hz,List.drop_succ_cons,List.drop_zero,
    List.take_succ_cons,List.take_zero,List.append_assoc,List.cons_append,List.nil_append]
    using ho zs j hj

end
end Replay.Host.Binary
