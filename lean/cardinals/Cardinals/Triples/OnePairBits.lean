module

public import Cardinals.Triples.OnePairHeader

/-!
# The two tests saved at a strict cell

The comparison on headers keeps the boundary fixed. It compares
both readings at every later slot. It need not require that the
six eligibility coordinates coincide, or compare stored bits.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.OnePair
open Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {q : Bool} {g e s A T W U h i r a z : V}
    {t : Valid q g e s} {b : Labels s}
    {L K : Slots t b} {C : Comparison L} {P : RankTest L r}

/-- An existential at the current column, with no change of rank.
The witness moves in the image and extends under enlargement. -/
def someArg (D : RankTest (L.prod K) r) : RankTest L r where
  holds S a := ∃ z, (Premises.bind D).sat S a z
  defined := by
    have := (Premises.bind D).defined
    apply Definable.exs
    apply DefinableRel₃.comp (P := (Premises.bind D).sat) <;> infer_instance
  image src dst ha f moved hit := by
    obtain ⟨z,hz,yes⟩ := hit
    have now := D.image src dst ((L.prod_valid K _ _ _).mpr ⟨ha,hz⟩) f moved yes
    rw [L.prod_push] at now
    exact ⟨_,K.push_valid f hz (moved 0 zero_le).1 dst.start,now⟩
  grow src dst ha up hit := by
    obtain ⟨z,hz,yes⟩ := hit
    have now := D.grow src dst ((L.prod_valid K _ _ _).mpr ⟨ha,hz⟩) up yes
    rw [L.prod_extend] at now
    exact ⟨_,K.extend_valid hz (up.mono zero_le) dst.start,now⟩

def doubleRead (G R N : RankTest (L.prod K) r) :=
  someArg (G.both (R.both N))

def doubleReject (G R N : RankTest (L.prod K) r) :=
  someArg ((G.raise (lt_add_one r).le).both (R.K.both N.K))

variable {G R N : RankTest (L.prod K) r}

/-- A guard tests only the boundary and qualification of the two
inputs. The header is the left component throughout. -/
theorem doubleRead_inc (g₀ : G.Increasing (C.lift K)) (p : R.Increasing (C.lift K))
    (n : N.Increasing (C.lift K)) : (doubleRead G R N).Increasing C := by
  intro S a d col ha hd rel hit
  obtain ⟨z,sat⟩ := hit
  exact ⟨z,(g₀.both (p.both n)).bind col ha hd rel sat⟩

/-- In the second bit there are two reversals. The command denies
an existential containing *both* rejections. -/
theorem second_inc (g₀ : G.Increasing (C.lift K).reverse) (p : R.Increasing (C.lift K))
    (n : N.Increasing (C.lift K)) : (doubleReject G R N).K.Increasing C := by
  have d : (doubleReject G R N).Increasing C.reverse := by
    intro S a v col ha hv rel hit
    obtain ⟨z,sat⟩ := hit
    have back := ((g₀.raise (lt_add_one r).le).both (p.reject.both n.reject)).bind_reverse
    exact ⟨z,back col ha hv rel sat⟩
  exact d.reject

/-- Only rollback of the earlier header is required. The inclusion
does not compare any bits, which are still being constructed. -/
def HeaderOrder (C : Comparison L) (A T a : V) :=
  ∀ (x : Labels s) (u : V), L.valid x u →
    a = L.extend x (point t T 0) u → Rollback C (point t A 0) x u

theorem rolls_of_inc (inc : P.Increasing C) (hdr : HeaderOrder C A T a) :
    Stored.Rolls P A T a := by
  intro U X u _ dst hu eq f fix move yes
  have le := (move 0 zero_le).1
  exact inc dst (L.push_valid f hu le dst.start)
    (L.extend_valid hu (t.table.le_trans (f.grows _) le) dst.start)
    (hdr _ u hu eq f _ fix le dst.start) yes

theorem cannot_reject_twice (col : Column t r T) (ha : L.valid (point t T 0) a)
    (yes : P.holds T a) : P.K.K.holds T a := by
  rintro ⟨f,X,_,dst,sent,no⟩
  have high := (lt_add_one (r+1)).le
  have move := sent.mono ((lt_add_one r).le.trans high)
  exact P.conflict (dst.truncate high)
    (L.push_valid f ha (move 0 zero_le).1 dst.start) no
    (P.image col (dst.truncate ((lt_add_one r).le.trans high)) ha f move yes)

/-- An actual double reading would be stored after one edge,
contrary to the first qualification command passed over the edge. -/
theorem first_filter (d : Header L i) (ri : r ≤ i)
    (eligible : Position t (d.spine a) T i (i+1)) (hi : i ≤ h) (one : 0+1 ≤ h)
    (step : Edge t h T W) (ha : L.valid (point t T 0) a)
    (no : (d.bit (doubleRead G R N) ri).K.holds T a)
    (hz : K.valid (point t T 0) z) (ok : G.holds T ⟪a,z⟫)
    (p : R.holds T ⟪a,z⟫) (n : N.holds T ⟪a,z⟫) : False := by
  let bit := d.bit (doubleRead G R N) ri
  have st := d.write (P := doubleRead G R N) ri eligible step hi ha ⟨z,hz,ok,p,n⟩
  obtain ⟨_,_,v,_,move,_⟩ := eligible
  have start := t.table.lt_of_lt_of_le (d.above ha)
    (t.table.le_trans (extensive t v _) (move 0 zero_le).1)
  have deny := bit.K.pass step one start ha no
  exact bit.conflict (step.target.truncate one)
    (L.extend_valid ha (t.table.le_of_lt (step.sep zero_le zero_le)) step.target.start) deny st

/-- A simultaneous rejection pair would give the double rejection
of its existential. The stored second test contradicts this now. -/
theorem second_filter (ba : t.table.lt b (point t A 0))
    (eligible : Position t A T i (i+1)) (ir : r+1+1+1 ≤ i) (col : Column t (i+1) T)
    (ha : L.valid (point t T 0) a) (bit : Stored (doubleReject G R N).K i A (point t T 0) a)
    (g₀ : G.Increasing (C.lift K).reverse) (pos : R.Increasing (C.lift K))
    (neg : N.Increasing (C.lift K)) (hdr : HeaderOrder C A T a)
    (hz : K.valid (point t T 0) z) (ok : G.holds T ⟪a,z⟫)
    (p : R.K.holds T ⟪a,z⟫) (n : N.K.holds T ⟪a,z⟫) : False := by
  have bound := (lt_add_one (r+1)).le.trans ((lt_add_one (r+1+1)).le.trans
    (ir.trans (lt_add_one i).le))
  have yes : (doubleReject G R N).holds T a := ⟨z,hz,ok,p,n⟩
  exact bit.conflict ir ba col eligible (rolls_of_inc (second_inc g₀ pos neg) hdr)
    (cannot_reject_twice (col.truncate bound) ha yes)

end Cardinals.Triples.Code.Internal.OnePair
end