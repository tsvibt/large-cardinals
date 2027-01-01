module
public import Replay.Uniform

@[expose] public section

/-! Serialize the three finite prefix relations at a standard horizon.
All high bits of word representatives are ignored. Injectivity of the
packing is needed only after the prefix lengths have been identified. -/
set_option autoImplicit false
namespace Replay.Host.Uniform
open Natural
noncomputable section

private theorem pair : standard.Pairing :=
  standardBinary.pairing standardInduction standardLaws

private def codeBound (N D : ℕ) : ℕ :=
  standard.pack (List.replicate D (2^(N+1)))

private theorem code_le {N D n : ℕ} {xs : List ℕ} (hn : n ≤ N) (hx : xs.length ≤ D) :
    code standardBinary n xs ≤ codeBound N D := by
  apply pack_bound
  · rwa [List.length_map]
  simp only [List.forall_mem_map]
  intro x _
  exact (standardKey_range x n).2.le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hn))

private theorem keys_eq {N : ℕ} {xs ys : List ℕ}
    (hl : xs.length = ys.length) (he : code standardBinary N xs = code standardBinary N ys) :
    xs.map (fun x => standardBinary.key x N) = ys.map (fun y => standardBinary.key y N) :=
  Binary.pack_inj pair (by simp [hl]) he

private theorem append_eq {N w v : ℕ} {xs ys : List ℕ}
    (hl : xs.length = ys.length) (he : code standardBinary N xs = code standardBinary N ys)
    (hk : standardBinary.key w N = standardBinary.key v N) :
    code standardBinary N (xs ++ [w]) = code standardBinary N (ys ++ [v]) := by
  simp only [code,List.map_append,List.map_singleton,keys_eq hl he,hk]

private theorem restrict_eq {N n : ℕ} {xs ys : List ℕ} (hn : n ≤ N)
    (hl : xs.length = ys.length) (he : code standardBinary N xs = code standardBinary N ys) :
    code standardBinary n xs = code standardBinary n ys := by
  have h (x : ℕ) : standardBinary.key (standardBinary.key x N) n = standardBinary.key x n :=
    standardBinary.key_eq _ _ _ fun j hj => standardBinary.low x N j (lt_of_lt_of_le hj hn)
  have e := congrArg (List.map (fun x => standardBinary.key x n)) (keys_eq hl he)
  simp only [List.map_map,Function.comp_def,h] at e
  exact congrArg standard.pack e

/-- An arbitrary bounded four-place relation has a single exact
bitset representation, with no restriction on query arguments. -/
private theorem four (M : ℕ) (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (hp : ∀ i x y z, P i x y z → i ≤ M ∧ x ≤ M ∧ y ≤ M ∧ z ≤ M) :
    ∃ V, ∀ i x y z, standard.digit V (standard.pack [i,x,y,z]) = true ↔ P i x y z := by
  let D (j : ℕ) := ∃ i x y z, P i x y z ∧ standard.pack [i,x,y,z] = j
  have bound : ∀ j, D j → j < standard.pack (List.replicate 4 M) + 1 := by
    rintro _ ⟨i,x,y,z,h,rfl⟩
    apply Nat.lt_succ_of_le
    apply pack_bound le_rfl
    simpa only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
      using hp i x y z h
  obtain ⟨V,_,hv⟩ := bitset _ D bound
  refine ⟨V,fun i x y z => (hv _).trans ?_⟩
  constructor
  · rintro ⟨j,p,q,r,h,e⟩
    have he := Binary.pack_inj pair (by rfl) e
    simp only [List.cons.injEq,and_true] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    exact h
  · exact fun h => ⟨i,x,y,z,h,rfl⟩

private def HasPrefix (N D i Z : ℕ) : Prop :=
  i ≤ D ∧ ∃ zs : List ℕ, i = zs.length ∧ Z = code standardBinary N zs

private def HasAppend (N D i Z W Z' : ℕ) : Prop :=
  i ≤ D ∧ ∃ (zs : List ℕ) (w : ℕ), i = zs.length ∧ Z = code standardBinary N zs ∧
    W = standardBinary.key w N ∧ Z' = code standardBinary N (zs ++ [w])

private def HasView (N D i Z j Z' : ℕ) : Prop :=
  i ≤ D ∧ j < N ∧ ∃ zs : List ℕ, i = zs.length ∧ Z = code standardBinary N zs ∧
    Z' = code standardBinary (j+1) zs

private theorem prefixes (N D : ℕ) :
    ∃ L, ∀ i Z, standard.digit L (standard.pack [i,Z]) = true ↔ HasPrefix N D i Z := by
  let P (j : ℕ) := ∃ i Z, HasPrefix N D i Z ∧ standard.pack [i,Z] = j
  let M := max D (codeBound N D)
  have bound : ∀ j, P j → j < standard.pack (List.replicate 2 M) + 1 := by
    rintro _ ⟨i,Z,⟨hi,zs,rfl,rfl⟩,rfl⟩
    apply Nat.lt_succ_of_le
    apply pack_bound le_rfl
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨hi.trans (le_max_left _ _),(code_le le_rfl hi).trans (le_max_right _ _)⟩
  obtain ⟨L,_,hl⟩ := bitset _ P bound
  refine ⟨L,fun i Z => (hl _).trans ?_⟩
  constructor
  · rintro ⟨k,Y,h,e⟩
    have he := Binary.pack_inj pair (by rfl) e
    simp only [List.cons.injEq,and_true] at he
    obtain ⟨rfl,rfl⟩ := he
    exact h
  · exact fun h => ⟨i,Z,h,rfl⟩

private theorem appends (N D : ℕ) :
    ∃ J, ∀ i Z W Z', standard.digit J (standard.pack [i,Z,W,Z']) = true ↔
      HasAppend N D i Z W Z' := by
  let M := D + 2^(N+1) + codeBound N (D+1)
  apply four M
  rintro _ _ _ _ ⟨h,zs,w,rfl,rfl,rfl,rfl⟩
  have hx := code_le (N := N) (n := N) (D := D+1) le_rfl (Nat.le_succ_of_le h)
  have hy := code_le (N := N) (n := N) (xs := zs ++ [w]) (D := D+1) le_rfl (by simpa using h)
  have hw : standardBinary.key w N < 2^(N+1) := (standardKey_range w N).2
  unfold M
  omega

private theorem views (N D : ℕ) :
    ∃ H, ∀ i Z j Z', standard.digit H (standard.pack [i,Z,j,Z']) = true ↔
      HasView N D i Z j Z' := by
  let M := D + N + codeBound N D
  apply four M
  rintro _ _ j _ ⟨h,hj,zs,rfl,rfl,rfl⟩
  have hx := code_le (N := N) (n := N) le_rfl h
  have hy := code_le (N := N) (n := j+1) hj h
  unfold M
  omega

/-- A finite collection of tables covers all lists up to depth D,
including the empty prefix, with exact append and visibility operations. -/
theorem encode (N cap D : ℕ) : ∃ L J H, Exact ⟨N,cap,D,L,J,H⟩ := by
  obtain ⟨L,hl⟩ := prefixes N D
  obtain ⟨J,hj⟩ := appends N D
  obtain ⟨H,hh⟩ := views N D
  refine ⟨L,J,H,?_,?_,?_,?_⟩
  · refine ⟨(hl 0 0).mpr ⟨Nat.zero_le _,[],rfl,rfl⟩,?_,?_,?_⟩
    · intro w
      exact (hj _ _ _ _).mpr ⟨Nat.zero_le _,[],w,rfl,rfl,rfl,rfl⟩
    · intro j lt
      exact (hh _ _ _ _).mpr ⟨Nat.zero_le _,lt,[],rfl,rfl,rfl⟩
    · intro i Z x hi
      refine ⟨fun h => ?_,fun w Z' h => ?_,fun j Z' h => ?_⟩
      · obtain ⟨_,zs,rfl,rfl⟩ := (hl _ _).mp h
        exact (hl _ _).mpr ⟨hi,x :: zs,rfl,rfl⟩
      · obtain ⟨_,zs,v,rfl,rfl,hv,rfl⟩ := (hj _ _ _ _).mp h
        exact (hj _ _ _ _).mpr ⟨hi,x :: zs,v,rfl,rfl,hv,rfl⟩
      · obtain ⟨_,lt,zs,rfl,rfl,rfl⟩ := (hh _ _ _ _).mp h
        exact (hh _ _ _ _).mpr ⟨hi,lt,x :: zs,rfl,rfl,rfl⟩
  · exact fun i Z h => ((hl i Z).mp h).2
  · intro zs w Z' h
    obtain ⟨_,ys,v,hl',he,hv,rfl⟩ := (hj _ _ _ _).mp h
    exact (append_eq hl' he hv).symm
  · intro zs j Z' lt h
    obtain ⟨_,_,ys,hl',he,rfl⟩ := (hh _ _ _ _).mp h
    exact (restrict_eq lt hl' he).symm

end
end Replay.Host.Uniform
