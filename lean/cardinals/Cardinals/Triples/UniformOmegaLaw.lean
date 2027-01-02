module

public import Cardinals.Triples.UniformOmegaEval

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Cardinals.Triples.Reflection Cardinals.Omega
namespace Cardinals.Triples.UniformOmega
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {T : SetTheory} [T.Presentation 𝚺 1]

open Entailment
local notation "U" => Theory.internalize V T
local notation "Frm" => Bootstrapping.Semiformula V ℒₛₑₜ
local notation "bv'" => Bootstrapping.Semiterm.bvar
local notation "fv'" => Bootstrapping.Semiterm.fvar

open scoped Cardinals.Triples.Internal
open Bootstrapping.Arithmetic

def gate (P : SetTheorySemisentence 3) : SetTheorySemisentence 5 :=
  (((dom0 ⇜ ![#0]) ⋏ (dom0 ⇜ ![#1])) ⋏
   ((dom0 ⇜ ![#2]) ⋏ ((dom0 ⇜ ![#3]) ⋏ (dom0 ⇜ ![#4])))) ⋏
   ((P ⇜ ![#0,#1,#2]) ⋏ ((validTerm ⇜ ![#0]) ⋏ (validTerm ⇜ ![#1])))

def testPair (R : SetTheorySemisentence 7) : SetTheorySemisentence 5 :=
  ∀¹ ∀¹ ((((dom0 ⇜ ![#0]) ⋏ (evalGraph ⇜ ![#0,#5,#2])) ⋏
     (((dom0 ⇜ ![#1]) ⋏ (evalGraph ⇜ ![#1,#5,#3])) ⋏ ⊤)) 🡒 R)

def law (P : SetTheorySemisentence 3) (R : SetTheorySemisentence 7)
    (Q : SetTheorySemisentence 5) : SetTheorySentence :=
  ∀¹ ∀¹ ∀¹ ∀¹ ∀¹ (gate P 🡒 (testPair R 🡘 Q))

theorem law_proof {P : SetTheorySemisentence 3} {R : SetTheorySemisentence 7}
    {Q : SetTheorySemisentence 5}
    (h : ∀ (W : World) (a b c y r : W.N),
      (W.carrier ⊧/![a.val,b.val,c.val] P) → IsUTerm ℒₒᵣ a → IsUTerm ℒₒᵣ b →
      ((W.carrier ⊧/![(termVal ?[y] a).val,(termVal ?[y] b).val,
        a.val,b.val,c.val,y.val,r.val] R) ↔
        (W.carrier ⊧/![a.val,b.val,c.val,y.val,r.val] Q))) :
    𝗭 ⊢ law P R Q := by
  apply SetTheory.complete.{0}
  intro M _ _ _
  let W : World := ⟨M, inferInstance, inferInstance, inferInstance⟩
  suffices ∀ r y c b a : M, (((a ∈ ω ∧ b ∈ ω) ∧ (c ∈ ω ∧ y ∈ ω ∧ r ∈ ω)) ∧
      ((M ⊧/![a,b,c] P) ∧ (M ⊧/![a] validTerm) ∧ (M ⊧/![b] validTerm))) →
      ((∀ v u : M, ((u ∈ ω ∧ (M ⊧/![u,y,a] evalGraph)) ∧
        (v ∈ ω ∧ (M ⊧/![v,y,b] evalGraph))) → (M ⊧/![u,v,a,b,c,y,r] R)) ↔
        (M ⊧/![a,b,c,y,r] Q)) by
    simpa [law, gate, testPair, dom0, show translation.domain = Omega.domain from rfl,
      Omega.domain, Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq,
      Matrix.comp_vecCons', Matrix.constant_eq_singleton] using this
  rintro r y c b a ⟨⟨⟨ha,hb⟩,hc,hy,hr⟩,hp,ta,tb⟩
  let A : W.N := ⟨a, (dom_iff _).mpr ha⟩
  let B : W.N := ⟨b, (dom_iff _).mpr hb⟩
  let Y : W.N := ⟨y, (dom_iff _).mpr hy⟩
  rw [← h W A B ⟨c, (dom_iff _).mpr hc⟩ Y ⟨r, (dom_iff _).mpr hr⟩ hp
    ((validTerm_iff W A).mp ta) ((validTerm_iff W B).mp tb)]
  constructor
  · intro d
    exact d _ _ ⟨⟨(dom_iff _).mp (termVal ?[Y] A).dom, (evalGraph_iff W _ Y A).mpr rfl⟩,
      (dom_iff _).mp (termVal ?[Y] B).dom, (evalGraph_iff W _ Y B).mpr rfl⟩
  · rintro d v u ⟨⟨hu,eu⟩,hv,ev⟩
    have e := (evalGraph_iff W ⟨u, (dom_iff _).mpr hu⟩ Y A).mp eu
    have f := (evalGraph_iff W ⟨v, (dom_iff _).mpr hv⟩ Y B).mp ev
    rw [← e, ← f] at d
    exact d

def valueRule (P : SetTheorySemisentence 3) (f : (ℒₒᵣ).Func 2) :=
  law P (operation f ⇜ ![#0,#1,#6]) (evalGraph ⇜ ![#4,#3,#2])

def typedRule (P : SetTheorySemisentence 3) : SetTheorySentence :=
  ∀¹ ∀¹ ∀¹ ∀¹ ∀¹ (gate P 🡒 (validTerm ⇜ ![#2]))

theorem typed_proof {P : SetTheorySemisentence 3}
    (h : ∀ (W : World) (a b c : W.N), (W.carrier ⊧/![a.val,b.val,c.val] P) →
      IsUTerm ℒₒᵣ a → IsUTerm ℒₒᵣ b → IsUTerm ℒₒᵣ c) : 𝗭 ⊢ typedRule P := by
  apply SetTheory.complete.{0}
  intro M _ _ _
  let W : World := ⟨M, inferInstance, inferInstance, inferInstance⟩
  simp [typedRule, gate, dom0, show translation.domain = Omega.domain from rfl,
    Omega.domain, Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq,
    -and_imp]
  intro r y c b a ha hb hc _ _ hp ta tb
  exact (validTerm_iff W ⟨c,(dom_iff _).mpr hc⟩).mpr
    (h W ⟨a,(dom_iff _).mpr ha⟩ ⟨b,(dom_iff _).mpr hb⟩ _ hp
      ((validTerm_iff W _).mp ta) ((validTerm_iff W _).mp tb))

theorem add_law {P : SetTheorySemisentence 3}
    (h : ∀ (W : World) (a b c : W.N), (W.carrier ⊧/![a.val,b.val,c.val] P) →
      c = a ^+ b) : (𝗭 ⊢ typedRule P) ∧ (𝗭 ⊢ valueRule P .add) := by
  constructor
  · apply typed_proof
    intro W a b c hp ha hb
    rw [h W a b c hp, qqAdd]
    simp [ha, hb]
  · apply law_proof
    intro W a b c y r hp ha hb
    rw [h W a b c hp]
    simp [operation,
      show translation.func .add = graph .add from rfl, graph, Semiformula.Operator.val,
      evalGraph_iff, termVal_add ha hb, Omega.Internal.eq_iff_val, Omega.Internal.val_add]

theorem mul_law {P : SetTheorySemisentence 3}
    (h : ∀ (W : World) (a b c : W.N), (W.carrier ⊧/![a.val,b.val,c.val] P) →
      c = a ^* b) : (𝗭 ⊢ typedRule P) ∧ (𝗭 ⊢ valueRule P .mul) := by
  constructor
  · apply typed_proof
    intro W a b c hp ha hb
    rw [h W a b c hp, qqMul]
    simp [ha, hb]
  · apply law_proof
    intro W a b c y r hp ha hb
    rw [h W a b c hp]
    simp [operation,
      show translation.func .mul = graph .mul from rfl, graph, Semiformula.Operator.val,
      evalGraph_iff, termVal_mul ha hb, Omega.Internal.eq_iff_val, Omega.Internal.val_mul]

end Cardinals.Triples.UniformOmega
end
