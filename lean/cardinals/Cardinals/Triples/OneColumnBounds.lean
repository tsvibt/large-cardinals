module

public import Cardinals.Triples.TwoHuge
public import Cardinals.Triples.OneColumn

/-!
# The one-column consequence in set theory

The reduction transfers to Zermelo set theory, allowing models with
nonstandard ω. The two-huge upper bound then transfers to C as well.
-/
@[expose] public section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.OneColumn

theorem transfer : 𝗭 ⊢ Omega.translation.translate F 🡒 Omega.translation.translate C := by
  simpa using Omega.transfer_z f_implies_c

theorem twoHuge_proves_C : twoHuge ⊢ Omega.translation.translate C :=
  Upper.apply_PA (p := Code.presentation false) twoHuge_proves_F base_subset f_implies_c

end Cardinals.Triples.OneColumn
