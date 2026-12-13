import VerifiedTalmud.Catalog

namespace Talmud.ModiimReversal
open Catalog
set_option autoImplicit false

def journey (o c l : Prop) := ((o ∧ c ∧ ¬l) ∨ (¬o ∧ ¬c ∧ l))

theorem reverseCases (o c l : Prop) (h : journey o c l) : (l ↔ ¬o) ∧ (c ↔ ¬l) := by
  unfold journey at *
  grind

theorem countercases : journey True True False ∧ journey False False True := by
  unfold journey at *
  grind

end Talmud.ModiimReversal
