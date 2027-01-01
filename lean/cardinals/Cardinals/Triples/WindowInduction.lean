module

public import Cardinals.Elementary
public import Cardinals.Triples.Huge

/-!
# U3. Reflecting one extension of a window back to the original width

A fixed formula with four slots permits induction inside the source structure.
The target supplies one extension at a time. No external iteration of the
embedding is involved. A concrete window formula below accepts the defining
formula for a row as its only syntactic parameter.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.WindowInduction

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
  {M : Type*} [SetStructure M] {k l d : V}

/-- The induction predicate has three set parameters and a single variable. -/
theorem shifted_definable (W : SetTheorySemisentence 4) (k l d : V) :
    ℒₛₑₜ-predicate (fun n : V => V ⊧/![succ (succ (succ n)),k,l,d] W) := by
  let φ : SetTheorySemisentence 4 :=
    f“n k l d. !W (!succ.dfn (!succ.dfn (!succ.dfn n))) k l d”
  use (Rew.embSubsts ![#0,&k,&l,&d]) ▹ φ
  intro v
  rw [Semiformula.eval_embSubsts]
  simp [φ, Function.comp_def, Matrix.comp_vecCons']

/-- The target length is given as j(succ n), so the two membership structures
can have different underlying types. The same j and W work at every index. -/
theorem reflect {j : V → M} (hj : Elementary j) (W : SetTheorySemisentence 4)
    {k l d : V} (base : V ⊧/![3,k,l,d] W)
    (step : ∀ n ∈ (ω : V), (V ⊧/![n,k,l,d] W) → M ⊧/![j (succ n),j k,j l,j d] W) :
    ∀ n ∈ (ω : V), V ⊧/![succ (succ (succ n)),k,l,d] W := by
  refine naturalNumber_induction _ (shifted_definable W k l d) base ?_
  intro n hn h
  apply (hj W _).mpr
  have w := step _ (ω_succ_closed (ω_succ_closed (ω_succ_closed hn))) h
  rw [Matrix.fun_eq_vec_four (j ∘ ![succ (succ (succ (succ n))),k,l,d])]
  exact w

/-- At position i the formula receives the final ordinal d (the width is
succ d), the row label, and the four consecutive ordinary values. -/
def At (Row : SetTheorySemisentence 6) (d w v i : V) : Prop :=
  V ⊧/![d,w ‘ i,v ‘ i,v ‘ (succ i),v ‘ (succ (succ i)),v ‘ (succ (succ (succ i)))] Row

def atDef (Row : SetTheorySemisentence 6) : SetTheorySemisentence 4 :=
  “d w v i. ∃ j k l, !isSucc j i ∧ !isSucc k j ∧ !isSucc l k ∧
    ∃ q a b c t, !value.dfn q w i ∧ !value.dfn a v i ∧ !value.dfn b v j ∧
      !value.dfn c v k ∧ !value.dfn t v l ∧ !Row d q a b c t”

instance at_defined (Row : SetTheorySemisentence 6) :
    ℒₛₑₜ-relation₄[V] (At Row) via (atDef Row) :=
  ⟨fun _ => by simp [atDef,At]⟩

/-- n counts the windows. The two sequences are actual graph codes. -/
def Graphs (Row : SetTheorySemisentence 6) (n k l d v w : V) : Prop :=
  v ∈ (succ d) ^ (succ (succ (succ n))) ∧ IsFunction w ∧ domain w = n ∧
    (∀ i ∈ succ (succ (succ n)), ∀ j ∈ succ (succ (succ n)), i ∈ j → v ‘ i ∈ v ‘ j) ∧
    v ‘ n = k ∧ v ‘ (succ n) = l ∧ v ‘ (succ (succ n)) = d ∧ ∀ i ∈ n, At Row d w v i

def graphsDef (Row : SetTheorySemisentence 6) : SetTheorySemisentence 6 :=
  f“n k l d v w. ∃ r s t, !isSucc r n ∧ !isSucc s r ∧ !isSucc t s ∧
    v ∈ !function.dfn (!succ.dfn d) t ∧ !IsFunction.dfn w ∧ !domain.dfn w = n ∧
    (∀ i ∈ t, ∀ j ∈ t, i ∈ j → !value.dfn v i ∈ !value.dfn v j) ∧
    !value.dfn v n = k ∧ !value.dfn v r = l ∧ !value.dfn v s = d ∧
    ∀ i ∈ n, !(atDef Row) d w v i”

instance graphs_defined (Row : SetTheorySemisentence 6) :
    Defined (fun v : Fin 6 → V => Graphs Row (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
      (graphsDef Row) :=
  ⟨fun _ => by simp [graphsDef,Graphs,-mem_succ_iff]⟩

/-- m counts the marks, not the windows. -/
def Windows (Row : SetTheorySemisentence 6) (m k l d : V) : Prop :=
  IsOrdinal k ∧ IsOrdinal l ∧ IsOrdinal d ∧ k ∈ l ∧ l ∈ d ∧
    ∃ n ∈ (ω : V), m = succ (succ (succ n)) ∧ ∃ v w, Graphs Row n k l d v w

def W (Row : SetTheorySemisentence 6) : SetTheorySemisentence 4 :=
  “m k l d. !IsOrdinal.dfn k ∧ !IsOrdinal.dfn l ∧ !IsOrdinal.dfn d ∧ k ∈ l ∧ l ∈ d ∧
    ∃ o, !isω o ∧ ∃ n ∈ o, ∃ r s, !isSucc r n ∧ !isSucc s r ∧ !isSucc m s ∧
      ∃ v w, !(graphsDef Row) n k l d v w”

instance W_defined (Row : SetTheorySemisentence 6) :
    ℒₛₑₜ-relation₄[V] (Windows Row) via (W Row) :=
  ⟨fun _ => by simp [W,Windows]⟩

theorem eval_W (Row : SetTheorySemisentence 6) (m k l d : V) :
    (V ⊧/![m,k,l,d] (W Row)) ↔ Windows Row m k l d := by simp

theorem graphs_iff {Row : SetTheorySemisentence 6} {n : V} (hn : n ∈ (ω : V)) :
    Windows Row (succ (succ (succ n))) k l d ↔
      IsOrdinal k ∧ IsOrdinal l ∧ IsOrdinal d ∧ k ∈ l ∧ l ∈ d ∧
      ∃ v w, Graphs Row n k l d v w := by
  simp [Windows, hn]

/-- Append a single value to an ordinal-indexed internal sequence. -/
theorem append {f D n x : V} (h : f ∈ D ^ n) (hx : x ∈ D) :
    insert ⟨n,x⟩ₖ f ∈ D ^ (succ n) := by
  have fn := IsFunction.of_mem h
  have fresh : n ∉ domain f := by rw [domain_eq_of_mem_function h]; exact mem_irrefl _
  have fi := IsFunction.insert f n x fresh
  have dom : domain (insert ⟨n,x⟩ₖ f) = succ n := by
    rw [domain_insert,domain_eq_of_mem_function h,succ]
  rw [← dom]
  apply mem_function_of_mem_function_of_subset (IsFunction.mem_function _)
  rw [range_insert]
  intro y hy
  rcases mem_insert.mp hy with rfl | old
  · exact hx
  · exact range_subset_of_mem_function h _ old

/-- No row is needed for the three original marks. -/
theorem start (Row : SetTheorySemisentence 6) (od : IsOrdinal d)
    (kl : k ∈ l) (ld : l ∈ d) : Windows Row 3 k l d := by
  have ol := IsOrdinal.of_mem ld
  have ok := IsOrdinal.of_mem kl
  have kd := od.transitive _ ld _ kl
  let f₀ := insert ⟨(0 : V),k⟩ₖ (∅ : V)
  let f₁ := insert ⟨(1 : V),l⟩ₖ f₀
  let v := insert ⟨(2 : V),d⟩ₖ f₁
  have emp : (∅ : V) ∈ (succ d) ^ (0 : V) := by simp [zero_def,mem_function_iff]
  have a : f₀ ∈ (succ d) ^ (1 : V) := append emp (mem_succ_iff.mpr (.inr kd))
  have b : f₁ ∈ (succ d) ^ (2 : V) := append a (mem_succ_iff.mpr (.inr ld))
  have c : v ∈ (succ d) ^ (3 : V) := append b (mem_succ_self _)
  have x : v ‘ (0 : V) = k := Huge.value_eq c (by simp [v,f₀,f₁])
  have y : v ‘ (1 : V) = l := Huge.value_eq c (by simp [v,f₁])
  have z : v ‘ (2 : V) = d := Huge.value_eq c (by simp [v])
  refine ⟨ok,ol,od,kl,ld,0,zero_mem_ω,rfl,v,∅,c,IsFunction.empty,domain_empty,?_,x,y,z,?_⟩
  · intro i _ j hj ij
    change j ∈ succ (2 : V) at hj
    rcases mem_succ_iff.mp hj with rfl | hj
    · rcases (mem_two_iff _).mp ij with rfl | rfl
      · rwa [x,z]
      · rwa [y,z]
    · rcases (mem_two_iff _).mp hj with rfl | rfl
      · simp [zero_def] at ij
      · have eq : i = 0 := by simpa [one_def] using ij
        rwa [eq,x,y]
  · simp [zero_def]

/-- The U3 induction with the actual graph witnesses exposed. -/
theorem all_windows [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭] {j : V → M} (hj : Elementary j)
    (Row : SetTheorySemisentence 6) (od : IsOrdinal d) (kl : k ∈ l) (ld : l ∈ d)
    (step : ∀ m ∈ (ω : V), Windows Row m k l d →
      Windows Row (j (succ m)) (j k) (j l) (j d)) :
    ∀ n ∈ (ω : V), ∃ v w, Graphs Row n k l d v w := by
  have base := (eval_W Row _ _ _ _).mpr (start Row od kl ld)
  have run := reflect hj (W Row) base (fun m hm h =>
    (eval_W Row _ _ _ _).mpr (step m hm ((eval_W Row _ _ _ _).mp h)))
  intro n hn
  exact ((graphs_iff hn).mp ((eval_W Row _ _ _ _).mp (run n hn))).2.2.2.2.2

/-- The step may operate directly on the two old graphs. The indices and
the final three marks of the conclusion are forced by elementarity. -/
theorem of_graph_step [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭] {j : V → M} (hj : Elementary j)
    (Row : SetTheorySemisentence 6) (od : IsOrdinal d) (kl : k ∈ l) (ld : l ∈ d)
    (step : ∀ n ∈ (ω : V), ∀ v w, Graphs Row n k l d v w →
      ∃ v' w', Graphs Row (succ (j n)) (j k) (j l) (j d) v' w') :
    ∀ n ∈ (ω : V), ∃ v w, Graphs Row n k l d v w := by
  apply all_windows hj Row od kl ld
  rintro _ _ ⟨ok,ol,_,_,_,n,hn,rfl,v,w,g⟩
  have jn : j n ∈ (ω : M) := hj.omega_map ▸ (hj.mem_iff _ _).mp hn
  simp only [hj.succ_map]
  exact (graphs_iff (ω_succ_closed jn)).mpr ⟨(hj.ordinal_iff _).mp ok,
    (hj.ordinal_iff _).mp ol,(hj.ordinal_iff _).mp od,(hj.mem_iff _ _).mp kl,
    (hj.mem_iff _ _).mp ld,step n hn v w g⟩

/-- The source-side induction as one sentence of Zermelo theory.
The premise here is the step after reflecting it down. -/
def inductionSentence (φ : SetTheorySemisentence 4) : SetTheorySentence :=
  f“∀ k l d z, !isEmpty z →
      !φ (!succ.dfn (!succ.dfn (!succ.dfn z))) k l d →
      (∀ m ∈ !isω, !φ m k l d → !φ (!succ.dfn m) k l d) →
      ∀ n ∈ !isω, !φ (!succ.dfn (!succ.dfn (!succ.dfn n))) k l d”

theorem induction_in_Z (φ : SetTheorySemisentence 4) : 𝗭 ⊢ inductionSentence φ := by
  apply SetTheory.complete.{0}
  intro U _ _ _
  simp [inductionSentence, isEmpty_iff_eq_empty]
  intro k l d base step
  exact reflect (Elementary.identity (V := U)) φ base step

/-- The old graphs after padding to width succ d. The old ordinates are
strictly below d, and the row tests already refer to the new width. -/
structure Prefix (Row : SetTheorySemisentence 6) (n a b c d v w : V) : Prop where
  levels : v ∈ d ^ (succ (succ (succ n)))
  labels : IsFunction w
  len : domain w = n
  strict : (∀ i ∈ succ (succ (succ n)), ∀ j ∈ succ (succ (succ n)),
    i ∈ j → v ‘ i ∈ v ‘ j)
  first : v ‘ n = a
  second : v ‘ (succ n) = b
  last : v ‘ (succ (succ n)) = c
  rows : ∀ i ∈ n, At Row d w v i

/-- Appending a value at a fresh position does not change any old value. -/
theorem append_values {f n : V} (hf : IsFunction f) (dom : domain f = n) (x : V) :
    IsFunction (insert ⟨n,x⟩ₖ f) ∧ domain (insert ⟨n,x⟩ₖ f) = succ n ∧
    (insert ⟨n,x⟩ₖ f) ‘ n = x ∧ ∀ i ∈ n, (insert ⟨n,x⟩ₖ f) ‘ i = f ‘ i := by
  have h := IsFunction.insert f n x (by rw [dom]; exact mem_irrefl _)
  have g := IsFunction.mem_function (insert ⟨n,x⟩ₖ f)
  refine ⟨h,by rw [domain_insert,dom,succ],Huge.value_eq g (by simp),?_⟩
  intro i hi
  have m : i ∈ domain f := dom.symm ▸ hi
  obtain ⟨y,_,hy⟩ := exists_of_mem_function (IsFunction.mem_function f) i m
  rw [Huge.value_eq (IsFunction.mem_function f) hy]
  exact Huge.value_eq g (mem_insert.mpr (.inr hy))

theorem next_mem {i n : V} [o : IsOrdinal n] (hi : i ∈ n) : succ i ∈ succ n := by
  have oi := IsOrdinal.of_mem hi
  apply mem_succ_iff.mpr
  apply IsOrdinal.subset_iff.mp
  intro x hx
  rcases mem_succ_iff.mp hx with rfl | h
  · exact hi
  · exact o.transitive i hi x h

/-- Only one new row is required. Both new graphs are explicit sets of the
target model, including when the old length is nonstandard. -/
theorem Prefix.extend {Row : SetTheorySemisentence 6} {n a b c d v w z : V}
    (p : Prefix Row n a b c d v w) (hn : n ∈ (ω : V))
    (new : V ⊧/![d,z,a,b,c,d] Row) :
    Graphs Row (succ n) b c d
      (insert ⟨succ (succ (succ n)),d⟩ₖ v) (insert ⟨n,z⟩ₖ w) := by
  have on := IsOrdinal.nat hn
  let m := succ (succ (succ n))
  have om : IsOrdinal m := IsOrdinal.succ
  have a0 : n ∈ m := mem_subset_refl _ _ (mem_subset_refl _ _ (mem_succ_self _))
  have a1 : succ n ∈ m := mem_subset_refl _ _ (mem_succ_self _)
  have a2 : succ (succ n) ∈ m := mem_succ_self _
  obtain ⟨_,_,endV,oldV⟩ :=
    append_values (IsFunction.of_mem p.levels) (domain_eq_of_mem_function p.levels) d
  obtain ⟨funW,domW,endW,oldW⟩ := append_values p.labels p.len z
  have f := mem_function_of_mem_function_of_subset p.levels (mem_subset_refl d)
  refine ⟨append f (mem_succ_self d),funW,domW,?_,(oldV _ a1).trans p.second,
    (oldV _ a2).trans p.last,endV,?_⟩
  · intro i _ j hj ij
    rcases mem_succ_iff.mp hj with rfl | jm
    · rw [endV,oldV i ij]
      exact range_subset_of_mem_function p.levels _ (value_mem_range p.levels ij)
    · have im := om.transitive j jm i ij
      rw [oldV i im,oldV j jm]
      exact p.strict _ im _ jm ij
  · intro i hi
    rcases mem_succ_iff.mp hi with rfl | h
    · unfold At
      rw [endW,oldV _ a0,oldV _ a1,oldV _ a2,endV,p.first,p.second,p.last]
      exact new
    · have j := next_mem h
      have t := next_mem j
      have u := next_mem t
      have im := om.transitive _ a0 _ h
      have jm := om.transitive _ a1 _ j
      have tm := om.transitive _ a2 _ t
      unfold At
      rw [oldW _ h,oldV _ im,oldV _ jm,oldV _ tm,oldV _ u]
      exact p.rows i h

/-- A single target row suffices for all extensions. The padding hypothesis
supplies the old points and the transported rows as two internal graphs. -/
theorem of_padding [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭] {j : V → M} (hj : Elementary j)
    (Row : SetTheorySemisentence 6) (od : IsOrdinal d) (kl : k ∈ l) (ld : l ∈ d)
    {a z : M} (new : M ⊧/![j d,z,a,j k,j l,j d] Row)
    (pad : ∀ n ∈ (ω : V), ∀ v w, Graphs Row n k l d v w →
      ∃ v' w', Prefix Row (j n) a (j k) (j l) (j d) v' w') :
    ∀ n ∈ (ω : V), ∃ v w, Graphs Row n k l d v w := by
  apply of_graph_step hj Row od kl ld
  intro n hn v w g
  have jn : j n ∈ (ω : M) := hj.omega_map ▸ (hj.mem_iff _ _).mp hn
  obtain ⟨v',w',p⟩ := pad n hn v w g
  exact ⟨_,_,p.extend jn new⟩

end Cardinals.Triples.WindowInduction
