import VerifiedTalmud.Catalog

namespace Talmud.SolomonWording
open Catalog
set_option autoImplicit false

def report (p : Person) (m l w : Prop) := p=«rav-pappa» ∧ ((w ↔ m ∨ l))

theorem resolve (m l w : Prop) (h : report «rav-pappa» m l w) (x : ¬m) (y : w) : l ∧ ¬(w → m) := by
  unfold report at *
  grind

theorem equivocal : report «rav-pappa» True False True ∧ report «rav-pappa» False True True := by
  unfold report at *
  grind

end Talmud.SolomonWording
