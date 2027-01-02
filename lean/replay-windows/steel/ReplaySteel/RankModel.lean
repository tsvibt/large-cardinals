module
public import ReplaySteel.RankFormulas

@[expose] public section

/-! Replay's nonlogical ZFC axioms supply the SetModel laws.
Collection on the actual domain and two separations give Replacement. -/
open FirstOrder FirstOrder.Language SetModel Replay.Refutation.Hilbert
namespace ReplaySteel.Transfer
variable {V : Type} [L.Structure V]

private theorem scheme {k : ℕ} {P : (Fin k → V) → Prop} (h : DP P) (d : V) :
    ∃ p : Form, ∃ s : ℕ → V, ∀ σ : ℕ → V, (∀ i, k ≤ i → σ i = s i) →
      (p.eval rel σ ↔ P (fun i => σ i.val)) := by
  obtain ⟨n,φ,a,ha⟩ := h.exists_formula
  let v : Fin (n+k) → ℕ := Fin.append (fun i : Fin n => k + i.val) Fin.val
  have hv : ∀ i, v i < k+n := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · simp [v]
    simp only [v,Fin.append_right]
    omega
  obtain ⟨p,hp⟩ := translate φ v hv
  let s := fun i : ℕ => if hi : i-k < n then a ⟨i-k,hi⟩ else d
  refine ⟨p,s,fun σ hs => ?_⟩
  rw [ha]
  refine hp V rel (fun _ _ => Iff.rfl) _ _ ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_)
  · simp only [v,Fin.append_left]
    rw [hs _ (Nat.le_add_right _ _)]
    simp [s,i.isLt]
  simp [v]

theorem separation (Z : Sets.Axioms (rel (V := V))) (P : V → Prop)
    (h : DP fun c : Fin 1 → V => P (c 0)) (a : V) :
    ∃ b : V, ∀ x, x ∈ b ↔ x ∈ a ∧ P x := by
  obtain ⟨p,s,e⟩ := scheme h a
  obtain ⟨b,hb⟩ := Z.separate p s a
  refine ⟨b,fun x => (hb x).trans (and_congr_right fun _ => ?_)⟩
  exact e (assign s 0 x) fun i hi => by simp [assign,show i ≠ 0 by omega]

theorem collection (Z : Sets.Axioms (rel (V := V))) {F : V → V → Prop}
    (h : DP fun c : Fin 2 → V => F (c 0) (c 1)) (a : V)
    (ht : ∀ x, x ∈ a → ∃ y, F x y) :
    ∃ b : V, ∀ x, x ∈ a → ∃ y, y ∈ b ∧ F x y := by
  obtain ⟨p,s,e⟩ := scheme h a
  have key (x y : V) : p.eval rel (assign (assign s 0 x) 1 y) ↔ F x y :=
    e _ fun i hi => by simp [assign,show i ≠ 0 by omega,show i ≠ 1 by omega]
  obtain ⟨b,hb⟩ := Z.collect p s a (fun x hx => by
    obtain ⟨y,hy⟩ := ht x hx
    exact ⟨y,(key x y).2 hy⟩)
  refine ⟨b,fun x hx => ?_⟩
  obtain ⟨y,hy,hxy⟩ := hb x hx
  exact ⟨y,hy,(key x y).1 hxy⟩

theorem zfc (Z : Sets.Axioms (rel (V := V))) : IsZFC V := by
  have z : IsZ V := ⟨Z.ext,Z.pairing,Z.union,Z.power,Z.infinity,Z.foundation,separation Z⟩
  refine { toIsZ := z, replacement := ?_, choice := ?_ }
  · intro F h a hu
    have dF {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
        DP fun c => F (f c) (g c) := DP.comp₂ (P := F) h hf hg
    obtain ⟨a',ha⟩ := separation Z (fun x => ∃ y, F x y) (by prove_def) a
    obtain ⟨b,hb⟩ := collection Z (F := F) h a' fun x hx => ((ha x).1 hx).2
    obtain ⟨c,hc⟩ := separation Z (fun y => ∃ x, x ∈ a ∧ F x y) (by prove_def) b
    refine ⟨c,fun y => (hc y).trans (and_iff_right_of_imp ?_)⟩
    rintro ⟨x,hx,hxy⟩
    obtain ⟨w,hw,hxw⟩ := hb x ((ha x).2 ⟨hx,y,hxy⟩)
    exact hu x hx w y hxw hxy ▸ hw
  intro a ha hd
  obtain ⟨c,hc⟩ := Z.choice a ha (fun x y hx hy z hz hz' => hd x y hx hy ⟨z,hz,hz'⟩)
  refine ⟨c,fun x hx => ?_⟩
  obtain ⟨y,hy,hu⟩ := hc x hx
  exact ⟨y,fun z => ⟨fun h => hu z h.symm,fun e => e.symm ▸ hy.symm⟩⟩

/-- Interpret the membership symbol by the original binary relation. -/
abbrev structureOf {D : Type} (R : D → D → Prop) : L.Structure D where
  funMap := fun f => f.elim
  RelMap := fun r => match r with | .mem => fun v => R (v 0) (v 1)

end ReplaySteel.Transfer
