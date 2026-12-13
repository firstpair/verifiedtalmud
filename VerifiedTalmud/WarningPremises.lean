import VerifiedTalmud.Catalog

namespace Talmud.WarningPremises
open Catalog
set_option autoImplicit false

def inference (p : Person) (w k : Prop) := p=«rava» ∧ (w ∧ (k → ¬w))

theorem weakPoint (w k : Prop) (h : inference «rava» w k) : ¬k ∧ ¬(w → k) := by
  unfold inference at *
  grind

theorem contrast (w k : Prop) (h : w) (a : w → k) : ¬inference «rava» w k := by
  unfold inference at *
  grind

end Talmud.WarningPremises
