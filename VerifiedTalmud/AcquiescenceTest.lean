import VerifiedTalmud.Catalog

namespace Talmud.AcquiescenceTest
open Catalog
set_option autoImplicit false

def proposal (h c a : Prop) := ((h → a) ∧ (¬h ∧ a → c))

theorem assent (h c a : Prop) (x : proposal h c a) (y : ¬c) : a ↔ h := by
  unfold proposal at *
  grind

theorem undecided (h c : Prop) : (proposal h c True ∧ proposal h c False) ↔ ¬h ∧ c := by
  unfold proposal at *
  grind

end Talmud.AcquiescenceTest
