import VerifiedTalmud.Catalog

namespace Talmud.VineyardEating
open Catalog
set_option autoImplicit false

def meal (p : Person) (w s c : Prop) := p=«rava» ∧ (w ∧ ¬s ∧ ¬c)

theorem independent : ¬meal «rava» True True False ∧ ¬meal «rava» True False True := by
  unfold meal at *
  grind

theorem upgrade (w s c t : Prop) (x : meal «rava» w s c) : meal «rava» t s c ↔ t := by
  unfold meal at *
  grind

end Talmud.VineyardEating
