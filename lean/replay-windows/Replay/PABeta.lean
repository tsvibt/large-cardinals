module
public import Replay.PACore

@[expose] public section

/-! Extending Gödel's beta code in models of first-order PA.
All arithmetic is in the host. The simultaneous congruence argument
uses a definable invariant indexed by the number of residues imposed. -/
set_option autoImplicit false
namespace Replay.Host.PA
namespace CRT
variable {X : Type} [CommSemiring X]

def modulus (d i : X) : X := (i+1)*d+1

/-- Witnesses to invertibility modulo m, avoiding subtraction. -/
def Inv (m x : X) : Prop := ∃ u q, x*u = m*q + 1

theorem Inv.one (m : X) : Inv m 1 :=
  ⟨1,0,by simp⟩

theorem Inv.mul {m x y : X} (hx : Inv m x) (hy : Inv m y) : Inv m (x*y) := by
  obtain ⟨a,b,h⟩ := hx
  obtain ⟨c,d,e⟩ := hy
  refine ⟨a*c, m*b*d+b+d, ?_⟩
  rw [show x*y*(a*c) = x*a*(y*c) by ac_rfl,h,e]
  grind

/-- A multiple of y equal to an invertible residue modulo m
gives an inverse for y. -/
theorem Inv.of_eq {m x y s t : X} (hx : Inv m x) (e : y*s = m*t+x) : Inv m y := by
  obtain ⟨u,q,h⟩ := hx
  refine ⟨s*u,t*u+q,?_⟩
  rw [← mul_assoc,e,add_mul,h]
  grind

/-- For i < j with j-i dividing d, take e = d/(j-i).
Then M(i) * (j+1) * e has residue d modulo M(j). -/
theorem cross (i k e : X) :
    modulus (k*e) i * ((i+k+1)*e) =
      modulus (k*e) (i+k) * ((i+1)*e) + k*e := by
  unfold modulus
  grind

/-- Add a multiple of v to c, obtaining residue r modulo M(i). -/
theorem solve {d i v : X} (h : Inv (modulus d i) v) (c r : X) :
    ∃ w q, c + v*w = q*modulus d i+r := by
  obtain ⟨u,q,he⟩ := h
  let t := r + (i+1)*d*c
  refine ⟨u*t,q*t+c,?_⟩
  rw [← mul_assoc,he]
  unfold t modulus
  grind

variable [LinearOrder X] [IsStrictOrderedRing X] [Discrete X]

theorem lt_modulus (d i : X) : d < modulus d i := by
  rw [modulus,add_mul,one_mul]
  exact lt_of_le_of_lt (le_add_of_nonneg_left zero_le) (lt_add_of_pos_right _ zero_lt_one)

theorem inv_step {d : X} (hd : 0 < d) (j : X) : Inv (modulus d j) d := by
  have h : 1 ≤ d := by simpa using (succ_le 0 d).mpr hd
  obtain ⟨e,rfl⟩ := exists_add_of_le h
  refine ⟨(j+1)*((j+1)*(1+e)),j*(1+e)+e,?_⟩
  unfold modulus
  grind

def Common (n d : X) : Prop := ∀ k, 0 < k → k ≤ n → ∃ e, d = k*e

theorem inv_earlier {n d i j : X} (hd : 0 < d) (hc : Common n d) (h : i < j) (hj : j ≤ n) :
    Inv (modulus d j) (modulus d i) := by
  obtain ⟨k,rfl⟩ := exists_add_of_le h.le
  have hk : 0 < k := (lt_add_iff_pos_right i).mp h
  obtain ⟨e,rfl⟩ := hc k hk ((le_add_of_nonneg_left zero_le).trans hj)
  exact (inv_step hd _).of_eq (cross i k e)

/-- Every bounded initial segment of positive indices has a common
multiple above any prescribed bound. -/
theorem common_large (ind : Induction X) (u n : X) : ∃ d, u < d ∧ Common n d := by
  refine ind (fun n => ∃ d, u < d ∧ Common n d) ?_ ?_ ?_ n
  · unfold Common
    exact .ex (.conj (.lt (.const _) .top)
      (.all (.imp (.lt (.const _) .top)
        (.imp (.le .top (.lift (.lift .input)))
          (.ex (.eq (.lift (.lift .top)) (.mul (.lift .top) .top)))))))
  · exact ⟨u+1,lt_add_of_pos_right _ zero_lt_one,fun _ hk h0 => (not_le_of_gt hk h0).elim⟩
  rintro i ⟨d,hd,hc⟩
  refine ⟨d*(i+1),?_,?_⟩
  · rw [mul_add,mul_one]
    exact hd.trans_le (le_add_of_nonneg_left zero_le)
  intro j hj hji
  rcases hji.eq_or_lt with rfl|hlt
  · exact ⟨d,mul_comm _ _⟩
  have hle := (add_le_add_iff_right (1 : X)).mp ((succ_le j (i+1)).mpr hlt)
  obtain ⟨e,he⟩ := hc j hj hle
  exact ⟨e*(i+1),by rw [he,mul_assoc]⟩

/-- At k, c realizes the old residues below k. Adding any multiple of
v preserves them, and v is invertible at each remaining index. -/
def Stage (a b n d k : X) : Prop := ∃ c v,
  (∀ i, i < k → ∀ r, Beta a b i r → Beta c d i r) ∧
  (∀ i, i < k → ∃ q, v = q*modulus d i) ∧
  (∀ j, k ≤ j → j ≤ n → Inv (modulus d j) v)

omit [LinearOrder X] [IsStrictOrderedRing X] [Discrete X] in
theorem modulus_term {V : Type} [Frame X V] (d : X) {i : V → X} (hi : Term X i) :
    Term X (fun z => modulus d (i z)) := .add (.mul (.add hi (.const 1)) (.const d)) (.const 1)

omit [IsStrictOrderedRing X] [Discrete X] in
theorem stage_form (a b n d : X) : Form X (fun k => Stage a b n d k) := by
  unfold Stage Inv
  apply Form.ex
  apply Form.ex
  apply Form.conj
  · apply Form.all
    apply Form.imp (.lt .top (.lift (.lift (.lift .input))))
    apply Form.all
    exact .imp (beta_form (.const _) (.const _) (.lift .top) .top)
      (beta_form (.lift (.lift (.lift .top))) (.const _) (.lift .top) .top)
  apply Form.conj
  · apply Form.all
    apply Form.imp (.lt .top (.lift (.lift (.lift .input))))
    exact .ex (.eq (.lift (.lift .top)) (.mul .top (modulus_term d (.lift .top))))
  apply Form.all
  apply Form.imp (.le (.lift (.lift (.lift .input))) .top)
  apply Form.imp (.le .top (.const n))
  apply Form.ex
  apply Form.ex
  exact .eq (.mul (.lift (.lift (.lift .top))) (.lift .top))
    (.add (.mul (modulus_term d (.lift (.lift .top))) .top) (.const 1))

omit [Discrete X] in
theorem keep {c d i r v : X} (old : Beta c d i r) (hv : ∃ q, v = q*modulus d i) (w : X) :
    Beta (c+v*w) d i r := by
  obtain ⟨h,q,rfl⟩ := old
  obtain ⟨t,rfl⟩ := hv
  refine ⟨h,q+t*w,?_⟩
  unfold modulus
  grind

theorem stages (ind : Induction X) (a b n d : X) (hd : a < d) (hc : Common n d) :
    Stage a b n d n := by
  have hd' : 0 < d := lt_of_le_of_lt zero_le hd
  refine ind (fun k => k ≤ n → Stage a b n d k)
    (.imp (.le .input (.const n)) (stage_form a b n d)) ?_ ?_ n le_rfl
  · intro _
    exact ⟨0,1,fun _ hi => (not_lt_of_ge zero_le hi).elim,
      fun _ hi => (not_lt_of_ge zero_le hi).elim,fun _ _ _ => Inv.one _⟩
  intro k ih hk
  have hkn : k < n := (succ_le _ _).mp hk
  obtain ⟨c,v,hold,hm,hi⟩ := ih hkn.le
  obtain ⟨r,hr⟩ := rem_exists ind a (m := modulus b k) (lt_of_le_of_lt zero_le (lt_modulus b k))
  have hrd : r < modulus d k := by
    obtain ⟨_,q,ha⟩ := hr
    have hlea : r ≤ a := ha.symm ▸ le_add_of_nonneg_left zero_le
    exact lt_of_le_of_lt hlea (hd.trans (lt_modulus d k))
  obtain ⟨w,q,hw⟩ := solve (hi k le_rfl hkn.le) c r
  refine ⟨c+v*w,v*modulus d k,?_,?_,?_⟩
  · intro i hi' t ht
    have hik := (add_le_add_iff_right (1 : X)).mp ((succ_le i _).mpr hi')
    rcases hik.eq_or_lt with rfl|h
    · have eq := Rem.unique ht hr
      subst t
      exact ⟨hrd,q,hw⟩
    exact keep (hold _ h _ ht) (hm i h) w
  · intro i hi'
    have hik := (add_le_add_iff_right (1 : X)).mp ((succ_le i _).mpr hi')
    rcases hik.eq_or_lt with rfl|h
    · exact ⟨v,rfl⟩
    obtain ⟨p,hp⟩ := hm _ h
    exact ⟨p*modulus d k,by rw [hp]; ac_rfl⟩
  · intro j hj hjn
    have hkj := (succ_le _ _).mp hj
    exact (hi j hkj.le hjn).mul (inv_earlier hd' hc hkj hjn)

end CRT
open CRT

variable {X : Type} [CommSemiring X] [LinearOrder X] [IsStrictOrderedRing X] [Discrete X]

/-- A code for a nonstandard length need not be traversed externally.
Induction constructs the enlarged simultaneous residue. -/
theorem beta_extend (ind : Induction X) (a b n z : X) :
    ∃ c d, Beta c d n z ∧ ∀ i, i < n → ∀ r, Beta a b i r → Beta c d i r := by
  obtain ⟨d,hd,hc⟩ := common_large ind (a+z) n
  have ha := lt_of_le_of_lt (le_add_of_nonneg_right zero_le) hd
  have hz := lt_of_le_of_lt (le_add_of_nonneg_left zero_le) hd
  obtain ⟨c,v,hold,hm,hi⟩ := stages ind a b n d ha hc
  obtain ⟨w,q,hq⟩ := solve (hi n le_rfl le_rfl) c z
  exact ⟨c+v*w,d,⟨hz.trans (lt_modulus d n),q,hq⟩,fun i hi r h => keep (hold i hi r h) (hm i hi) w⟩

end Replay.Host.PA
