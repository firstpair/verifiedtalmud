import VerifiedTalmud.Catalog

namespace Talmud.ContradictionSequence
open Catalog
set_option autoImplicit false

def account (t c f : Prop) := ((f ∧ t → c))

theorem deduction (t c : Prop) (h : account t c True) : ¬c → ¬t := by
  unfold account at *
  grind

theorem reversal (t : Prop) : (account t True True ∧ account t False True) ↔ ¬t := by
  unfold account at *
  grind

end Talmud.ContradictionSequence
