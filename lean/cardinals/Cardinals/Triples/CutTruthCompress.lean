module

public import Cardinals.Triples.CutTruthSchedule

/-!
# Compress the failure of a rejection while retaining every old test
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.CutTruth
open Language IsMapping Code Code.Internal Bounded.Store.GroundCode

set_option maxHeartbeats 3500000

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {w a b x y i j k n r h l z p q e u v S T U W X Y Z : M}

theorem unpack (v : M) : ∃ w S a, v = ⟪w,S,a⟫ :=
  ⟨π₁ v,π₁ (π₂ v),π₂ (π₂ v),by rw [pair_unpair,pair_unpair]⟩

/-- A failed rejection on the last column of an (l+1)-edge chain
produces a hit at an image of the first column with l edges left.
The same action carries all the previously selected tokens. -/
theorem pull (P : Test M) (t : Good w) (av : Active t S)
    (front : Chain t (π₁ w) (l+1) S U) (high : P.rank < π₁ w)
    (miss : ¬P.reject.eval w U x) :
    ∃ X Y, Active t X ∧ Chain t (π₁ w) l X Y ∧ P.eval w X x ∧
      ∃ f : Action t (root t), f.Sends (π₁ w) S X := by
  have fail : (Premises.unbound (P.view t)).Failure U
      ((inert t).extend (point t S 0) (point t U 0) x) :=
    Classical.byContradiction fun no => miss ((P.rejects_iff t).mpr no)
  obtain ⟨D,head,last⟩ := front.unsnoc
  obtain ⟨f,_,live,hit⟩ := Premises.Failure.compress (P := Premises.unbound (P.view t))
    fail (a := x) trivial av.start front.edge last high
  obtain ⟨X,Y,short,sent,_⟩ := head.image f.allowed.1 live
  have active := av.image av.edge.source f.allowed.1 f.fixed sent (by
    rw [← sent _ le_rfl]
    exact short.source.visible)
  have move := f.sends_of_image sent
  exact ⟨X,Y,active,short,hit X short.source move,f,move⟩

namespace Book
variable (B : Book M) (g : M)

theorem row_pass (t : Good w) (av : Active t S) (step : Edge t (π₁ w) S U)
    (tall : B.cap ≤ π₁ w) (hit : B.holds ⟪w,S,a⟫ p) : B.holds ⟪w,U,a⟫ p :=
  (B.holds_at _ _ _ _).mpr ((B.row (π₁ p)).test.pass t av step
    ((B.bound _).trans tall) ((B.holds_at _ _ _ _).mp hit))

theorem row_image (t : Good w) (src : Column t (π₁ w) S) (dst : Column t (π₁ w) U)
    (f : Action t (root t)) (send : f.Sends (π₁ w) S U) (tall : B.cap ≤ π₁ w)
    (hit : B.holds ⟪w,S,a⟫ p) : B.holds ⟪w,U,a⟫ p := by
  have high := (B.bound (π₁ p)).trans tall
  exact (B.holds_at _ _ _ _).mpr ((B.row (π₁ p)).test.image t
    (src.truncate high) (dst.truncate high) f (send.mono high) ((B.holds_at _ _ _ _).mp hit))

variable {P : Test M} {d : ℕ}

/-- The local alternatives are open conditions. No truth decision at
the starting column is assumed. -/
theorem alternative (pos : B.row i = ⟨P,d⟩) (neg : B.row j = ⟨P.reject,d⟩)
    (op : (B.schedule g).Open u) :
    (B.schedule g).Open (insert ⟪i,e⟫ u) ∨ (B.schedule g).Open (insert ⟪j,e⟫ u) := by
  apply (B.schedule g).toTrials.compress op
  intro h l H L
  refine ⟨B.cap+(h+H),l+1+L,?_⟩
  intro v cap old
  obtain ⟨w,S,a,rfl⟩ := unpack v
  obtain ⟨big,t,av,Y,chain⟩ := space_iff.mp ((room_at _ _ _ _ _).mp cap)
  have tall : B.cap ≤ π₁ w := le_self_add.trans big
  have high : P.rank < π₁ w := by
    have m := (B.bound j).trans tall
    rw [neg] at m
    exact lt_iff_succ_le.mpr m
  obtain ⟨U,front,tail⟩ := chain.split_add
  have hh : h ≤ π₁ w := (le_self_add.trans le_add_self).trans big
  have hh' : H ≤ π₁ w := (le_add_self.trans le_add_self).trans big
  have active := av.follow front
  refine ⟨⟪w,U,a⟫,(room_at _ _ _ _ _).mpr (space_iff.mpr ⟨hh',t,active,Y,tail⟩),
    fun p hp => B.row_pass t av front.edge tall (old p hp),?_⟩
  intro no
  have miss := mt (B.read (w := w) (S := U) (a := a) (e := e) neg).mpr no
  obtain ⟨X,Z,ax,short,hit,f,moved⟩ := pull P t av front high miss
  refine ⟨⟪w,X,a⟫,(room_at _ _ _ _ _).mpr (space_iff.mpr ⟨hh,t,ax,Z,short⟩),?_⟩
  intro p hp
  rcases mem_bitInsert_iff.mp hp with rfl | prior
  · exact (B.read pos).mpr hit
  exact B.row_image t front.source short.source f moved tall (old p prior)

end Book

end Cardinals.Triples.Selection.CutTruth
end
