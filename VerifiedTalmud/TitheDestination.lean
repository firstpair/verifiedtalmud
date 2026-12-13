import VerifiedTalmud.Catalog

namespace Talmud.TitheDestination
open Catalog
set_option autoImplicit false

def reconciliation (p : Person) (grain animal consecrated : Prop) :=
  p = «rabbi-akiva» ∧ (grain ↔ animal) ∧ consecrated

theorem apparentConflict (g a c : Prop) (h : reconciliation «rabbi-akiva» g a c) :
    ¬(c → a) ↔ ¬g := by
  unfold reconciliation at *
  grind

theorem paired (g h a b : Prop) (x : reconciliation «rabbi-akiva» g a True)
    (y : reconciliation «rabbi-akiva» h b True) : (a ↔ b) ↔ (g ↔ h) := by
  unfold reconciliation at *
  grind

end Talmud.TitheDestination
