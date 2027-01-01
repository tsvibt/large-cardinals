module
public import ReplaySteel.TupleSection

@[expose] public section
/-! One internal number reads the policy for every opponent word. -/
open FirstOrder FirstOrder.Language SetModel Replay.Host
namespace ReplaySteel.Internal.Numerals
noncomputable section
open Classical
variable {V : Type} [L.Structure V] [IsZFC V] {s j k v w : V}

theorem key_inj (hj : j ∈ (omega : V)) (hk : k ∈ (omega : V))
    (hv : v ∈ power j) (hw : w ∈ power k) (eq : key j v = key k w) : j = k ∧ v = w := by
  have same (i : V) (hi : i ∈ (omega : V)) : (i ∈ v ∨ i = j) ↔ (i ∈ w ∨ i = k) := by
    rw [← (key_spec hj hv).2 i hi,← (key_spec hk hw).2 i hi,eq]
  have a := (same j hj).1 (.inr rfl)
  have b := (same k hk).2 (.inr rfl)
  have e : j = k := by
    rcases a with a|a
    · rcases b with b|b
      · exact (mem_asymm (mem_power.1 hw _ a) (mem_power.1 hv _ b)).elim
      exact b.symm
    exact a
  subst k
  refine ⟨rfl,SetModel.ext fun i => ?_⟩
  have read (hi : i ∈ j) := (same i (mem_omega_subset hj _ hi))
  constructor
  · intro t
    have h := mem_power.1 hv _ t
    exact ((read h).1 (.inl t)).resolve_right fun e => mem_irrefl _ (e ▸ h)
  intro t
  have h := mem_power.1 hw _ t
  exact ((read h).2 (.inl t)).resolve_right fun e => mem_irrefl _ (e ▸ h)

theorem obs_le {n : V} (hn : n ∈ (omega : V)) (hj : j ∈ n) (s : V) :
    obs s j ∈ (omega : V) ∧ obs s j ⊆ n := by
  have oj := mem_omega_subset hn _ hj
  unfold obs
  split
  · exact ⟨oj,(isOrd_of_mem_omega hn).1 _ hj⟩
  refine ⟨succ_mem_omega oj,fun i hi => ?_⟩
  rcases mem_succ.1 hi with hi|rfl
  · exact (isOrd_of_mem_omega hn).trans hi hj
  exact hj

def PolicyCode (n : NatObj V) (s σ : V) (a : NatObj V) : Prop :=
  ((probe V).digit a zero = true ↔ s = ∅) ∧
  ∀ w j : NatObj V, j < n →
    ((binary V).move ((probe V).digit a zero) a w j = true ↔
      j.val ∈ reply s σ n.val (word n.val w.val))

theorem policy_number (n : NatObj V) (s σ : V) : ∃ a, PolicyCode n s σ a := by
  let D := fun i : V => (i = ∅ ∧ s = ∅) ∨ ∃ j, j ∈ n.val ∧ ∃ w, w ∈ power (obs s j) ∧
    key (obs s j) w = i ∧ opair j w ∈ σ
  have bound (i : V) (hi : i ∈ (omega : V)) (h : D i) : i ∈ powTwo (succ n.val) := by
    apply (below_pow (succ_mem_omega n.mem) i hi).2
    intro l hl b
    rcases h with ⟨rfl,_⟩|⟨j,hj,w,hw,rfl,_⟩
    · exact (zero_bit hl b).elim
    obtain ⟨ok,sub⟩ := obs_le n.mem hj s
    rcases ((key_spec ok hw).2 l hl).1 b with t|rfl
    · exact mem_succ.2 (.inl (sub _ (mem_power.1 hw _ t)))
    exact ((isOrd_of_mem_omega ok).mem_succ_iff n.ord).2 sub
  obtain ⟨x,hx,h⟩ := encode (pow_mem (succ_mem_omega n.mem)) (sep (powTwo (succ n.val)) D)
    (mem_power.2 fun _ t => by rw [mem_sep (by unfold D; prove_def)] at t; exact t.1)
  have read (i : V) (hi : i ∈ (omega : V)) : Bit x i ↔ D i := by
    rw [h i hi,mem_sep (by unfold D; prove_def)]
    exact and_iff_right_of_imp (bound i hi)
  let a : NatObj V := ⟨x,hx⟩
  have side : (probe V).digit a zero = true ↔ s = ∅ := by
    change digitN a zero = true ↔ _
    rw [digit_true]
    change Bit x ∅ ↔ _
    rw [read _ empty_mem_omega]
    constructor
    · rintro (⟨_,e⟩|⟨j,hj,w,hw,e,_⟩)
      · exact e
      have ok := (obs_le n.mem hj s).1
      have b := ((key_spec ok hw).2 _ ok).2 (.inr rfl)
      rw [e] at b
      exact (zero_bit ok b).elim
    exact fun t => .inl ⟨rfl,t⟩
  refine ⟨a,side,?_⟩
  intro w j hj
  obtain ⟨ok,sub⟩ := obs_le n.mem hj s
  let k : NatObj V := ⟨obs s j.val,ok⟩
  have choice : (if (probe V).digit a zero then j else next j) = k := by
    apply NatObj.ext
    by_cases e : s = ∅
    · rw [ite_eq_left (side.2 e)]
      exact (ite_eq_left e : obs s j.val = j.val).symm
    rw [ite_eq_right (mt side.1 e)]
    exact (ite_eq_right e : obs s j.val = succ j.val).symm
  change digitN a (prefixKey w (if (probe V).digit a zero then j else next j)) = true ↔ _
  rw [choice,digit_true,read _ (prefixKey w k).mem,reply,mem_sep,and_iff_right (show j.val ∈ n.val from hj)]
  have cut_eq : cut (word n.val w.val) k.val = word k.val w.val := by
    apply SetModel.ext
    intro i
    rw [cut,mem_sep,word,mem_sep,word,mem_sep]
    exact ⟨fun t => ⟨t.1,t.2.2⟩,fun t => ⟨t.1,sub i t.1,t.2⟩⟩
  change D (key k.val (word k.val w.val)) ↔ opair j.val (cut (word n.val w.val) k.val) ∈ σ
  rw [cut_eq]
  constructor
  · rintro (⟨e,_⟩|⟨l,hl,u,hu,e,t⟩)
    · have b := ((key_spec ok (word_mem k.val w.val)).2 _ ok).2 (.inr rfl)
      rw [e] at b
      exact (zero_bit ok b).elim
    obtain ⟨len,rfl⟩ := key_inj (obs_le n.mem hl s).1 ok hu (word_mem k.val w.val) e
    have eq : l = j.val := by
      unfold obs at len
      split at len
      · exact len
      exact succ_inj len
    rwa [eq] at t
  exact fun t => .inr ⟨_,hj,_,word_mem _ _,rfl,t⟩

theorem PolicyCode.reply_eq {n a : NatObj V} {σ : V} (h : PolicyCode n s σ a)
    (w v : NatObj V) (out : ∀ j, j < n → (probe V).digit v j =
      (binary V).move ((probe V).digit a zero) a w j) :
    word n.val v.val = reply s σ n.val (word n.val w.val) := by
  apply SetModel.ext
  intro i
  rw [word,mem_sep]
  by_cases hi : i ∈ n.val
  · let j : NatObj V := ⟨i,mem_omega_subset n.mem i hi⟩
    rw [and_iff_right hi,← h.2 w j hi,← out j hi]
    exact (digit_true v j).symm
  exact iff_of_false (fun t => hi t.1) (fun t => hi (mem_power.1 (reply_mem _ _ _ _) _ t))

end
end ReplaySteel.Internal.Numerals
