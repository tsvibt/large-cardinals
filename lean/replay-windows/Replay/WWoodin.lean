module
public import Replay.WEmbedModel

@[expose] public section

/-! One Woodin, in the rank-segment presentation of strongness for A.
Only sets are quantified over. For each strength α the domain of the
embedding may be taken as high as desired, with no uniformity in α or θ.
The comparison with class embeddings by derived extenders is external. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W

def reaches (j k a : ℕ) : Pred :=
  conj (allP fun i => imp (mem i k) (app j i i))
    (exP fun y => conj (app j k y) (mem a y))

def agreesOn (j A v : ℕ) : Pred :=
  exP fun B => conj (app j A B) (allP fun x => imp (mem x v) (iffP (mem x A) (mem x B)))

/-- u = V_θ, v = V_α, k = critical point, A = parameter. -/
def witness (u v a k A : ℕ) : Pred :=
  exP fun m => exP fun j =>
    conj (transitive m) (conj (elementary j u m) (conj (reaches j k a)
      (conj (subset v m) (agreesOn j A v))))

def strong (d k A : ℕ) : Pred :=
  allP fun a => imp (mem a d) (imp (mem k a) (allP fun t =>
    imp (ordinal t) (imp (mem d t) (exP fun u => exP fun v =>
      conj (level t u) (conj (level a v) (witness u v a k A))))))

def woodin (d : ℕ) : Pred :=
  conj (card d) (conj (limit d) (conj (exP fun o => conj (omega o) (mem o d))
    (exP fun l => conj (level d l) (allP fun A => imp (subset A l)
      (exP fun k => conj (mem k d) (conj (card k) (strong d k A)))))))

def sentence : Form := exP woodin 0

variable {D : Type} (R : D → D → Prop) (s : ℕ → D)

def Reaches (j k a : D) :=
  (∀ i, R i k → App R j i i) ∧ ∃ y, App R j k y ∧ R a y

def AgreesOn (j A v : D) :=
  ∃ B, App R j A B ∧ ∀ x, R x v → (R x A ↔ R x B)

def Witness (u v a k A : D) :=
  ∃ m j, TransitiveSet R m ∧ Elementary R j u m ∧ Reaches R j k a ∧
    SubsetOf R v m ∧ AgreesOn R j A v

def Strong (d k A : D) :=
  ∀ a, R a d → R k a → ∀ t, Ordinal R t → R d t →
    ∃ u v, Level R t u ∧ Level R a v ∧ Witness R u v a k A

def Woodin (d : D) :=
  Card R d ∧ LimitOrd R d ∧ (∃ o, Omega R o ∧ R o d) ∧
    ∃ l, Level R d l ∧ ∀ A, SubsetOf R A l → ∃ k, R k d ∧ Card R k ∧ Strong R d k A

theorem reaches_eval {j k a n : ℕ} (hj : j < n) (hk : k < n) (ha : a < n) :
    (reaches j k a n).eval R s ↔ Reaches R (s j) (s k) (s a) := by
  simp (disch := omega) only [reaches,Reaches,conj_eval,
    allP_eval,imp_eval,mem_eval,app_eval,
    exP_eval,assign_same,assign_lt]

theorem agreesOn_eval {j A v n : ℕ} (hj : j < n) (hA : A < n) (hv : v < n) :
    (agreesOn j A v n).eval R s ↔ AgreesOn R (s j) (s A) (s v) := by
  simp (disch := omega) only [agreesOn,AgreesOn,exP_eval,
    conj_eval,app_eval,allP_eval,imp_eval,
    mem_eval,
    iffP_eval,assign_same,assign_lt]

theorem witness_eval {u v a k A n : ℕ} (hu : u < n) (hv : v < n) (ha : a < n) (hk : k < n) (hA : A < n) :
    (witness u v a k A n).eval R s ↔ Witness R (s u) (s v) (s a) (s k) (s A) := by
  simp (disch := omega) only [witness,Witness,exP_eval,
    conj_eval,transitive_eval,elementary_eval,reaches_eval,
    subset_eval,
    agreesOn_eval,assign_same,assign_lt]

theorem strong_eval {d k A n : ℕ} (hd : d < n) (hk : k < n) (hA : A < n) :
    (strong d k A n).eval R s ↔ Strong R (s d) (s k) (s A) := by
  simp (disch := omega) only [strong,Strong,allP_eval,
    imp_eval,mem_eval,ordinal_eval,exP_eval,
    conj_eval,
    level_eval,
    witness_eval,assign_same,assign_lt]

theorem woodin_eval {d n : ℕ} (hd : d < n) :
    (woodin d n).eval R s ↔ Woodin R (s d) := by
  simp (disch := omega) only [woodin,Woodin,conj_eval,
    card_eval,limit_eval,exP_eval,omega_eval,
    mem_eval,level_eval,allP_eval,imp_eval,
    subset_eval,
    strong_eval,assign_same,assign_lt]

theorem sentence_eval : sentence.eval R s ↔ ∃ d, Woodin R d := by
  simp (disch := omega) only [sentence,exP_eval,woodin_eval,assign_same]

/-- A meaning check against the eight fixed axioms and the full
parameter schemes of Separation and Collection. -/
theorem models_iff [Nonempty D] :
    Models R (Sets.nonlogical [sentence]) ↔ Sets.Axioms R ∧ ∃ d, Woodin R d := by
  rw [Sets.models_nonlogical]
  simp only [List.mem_singleton,forall_eq,sentence_eval,forall_const]

end Replay.Refutation.Hilbert.W
