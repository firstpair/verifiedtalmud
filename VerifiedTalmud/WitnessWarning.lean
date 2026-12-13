import VerifiedTalmud.Catalog

namespace Talmud.WitnessWarning
open Catalog
set_option autoImplicit false

def language (p : Person) (u r i : Prop) := p=«rava» ∧ (u ∧ (r ∨ i))

theorem translator (u r : Prop) : (language «rava» u r True ∧ ¬language «rava» u r False) ↔ u ∧ ¬r := by
  unfold language at *
  grind

theorem direction (u r i : Prop) (x : language «rava» u r i) (y : ¬r) : i ∧ ¬language «rava» r u i := by
  unfold language at *
  grind

end Talmud.WitnessWarning
