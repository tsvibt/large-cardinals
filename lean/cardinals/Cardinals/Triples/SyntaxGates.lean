module

public import Cardinals.Triples.SyntaxCompile

/-!
# Reading a compiled instruction

Certified addresses retain the rank and the raw frame index as well as
the represented test. In a binder we only consult the product sort
after checking the frame of the new argument.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Syntax
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 2200000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Signs
variable {p b n c z u v i j k r x a d e B H h : V}
    {t : Valid false (graph (world p)) (unit (world p)) (carrier (world p))}
    {o : Labels (carrier (world p))} {L K : Slots t o}
    {A C : RankTest L r}

def At (p i w : V) := i < len p ∧ row p i = w

theorem At.fields {tag f : V} (h : At p i ⟪r,d,tag,x,f⟫) :
    Written p i r d tag x f := by
  refine ⟨h.1,?_,?_,?_,?_,?_⟩ <;> simp only [dep,env,op,src,arg,h.2,pi₁_pair,pi₂_pair]

def Gives (p i d : V) {w : V} {t : Valid false (graph w) (unit w) (carrier w)}
    {o : Labels (carrier w)} {L : Slots t o} {r : V} (A : RankTest L r) :=
  i < len p ∧ dep p i = r ∧ env p i = d ∧ Reads p i A

theorem Gives.stored (g : Gives p i d A) (fr : Frame L d) : Stored p i A :=
  ⟨g.1,by rw [g.2.2.1]; exact fr,g.2.2.2⟩

def Data {w : V} {t : Valid false (graph w) (unit w) (carrier w)}
    {o : Labels (carrier w)} {L : Slots t o} {r : V} (A : RankTest L r) (x : V) :=
  ∀ S a, Clean w r S → Column t r S → L.valid (point t S 0) a →
    (⟪S,a⟫ ∈ x ↔ A.holds S a)

theorem At.load (h : At p i (leafRow r d x)) (fr : Frame L d) (data : Data A x) :
    Gives p i d A := by
  have f := At.fields (show At p i ⟪r,d,0,x,0⟫ from h)
  refine ⟨f.inside,f.depth,f.frame,(f.line fr).leaf ?_⟩
  rw [f.first]
  exact data

theorem At.copy (h : At p i (liftRow x d j)) (fr : Frame L d)
    (rx : r ≤ x) (lt : j < i) (prev : Gives p j e A) :
    Gives p i d (A.raise rx) := by
  have f := At.fields (show At p i ⟪x,d,1,j,0⟫ from h)
  refine ⟨f.inside,f.depth,f.frame,(f.line fr).copy rx ?_ ?_⟩
  · rwa [f.first]
  rw [f.first]
  exact prev.2.2.2

theorem At.both (h : At p i (meetRow r d j k)) (fr : Frame L d)
    (lt : j < i) (lt' : k < i) (prev : Gives p j d A) (other : Gives p k d C) :
    Gives p i d (A.both C) := by
  have f := At.fields (show At p i ⟪r,d,2,j,k⟫ from h)
  refine ⟨f.inside,f.depth,f.frame,(f.line fr).meet ?_ ?_ ?_ ?_⟩
  · rwa [f.first]
  · rwa [f.second]
  · rw [f.first]; exact prev.2.2.2
  rw [f.second]
  exact other.2.2.2

theorem At.reject (h : At p i (deny r d j)) (fr : Frame L d)
    (hb : o.val = base (world p)) (lt : j < i) (prev : Gives p j d A) :
    Gives p i d A.K := by
  have f := At.fields (show At p i ⟪r+1,d,3,j,0⟫ from h)
  refine ⟨f.inside,f.depth,f.frame,(f.line fr).reject hb ?_ ?_⟩
  · rwa [f.first]
  rw [f.first]
  exact prev.2.2.2

theorem At.project {R : RankTest (L.prod K) r} (h : At p i (projectRow r d j x))
    (fr : Frame L d) (fx : Frame K x) (lt : j < i) (prev : Gives p j e R) :
    Gives p i d (OnePair.someArg R) := by
  have f := At.fields (show At p i ⟪r,d,4,j,x⟫ from h)
  refine ⟨f.inside,f.depth,f.frame,(f.line fr).project ?_ ?_ ?_⟩
  · rw [f.second]; exact fx
  · rwa [f.first]
  rw [f.first]
  exact prev.2.2.2

end Cardinals.Triples.Code.Internal.MatrixPA.Syntax
end
