import VerifiedTalmud.Catalog

namespace Talmud.WovenBells
open Catalog
set_option autoImplicit false

def grounds (p : Person) (s w : Prop) := (p=«rabbi-oshaya» ∧ s) ∨ (p=«rava» ∧ w)

theorem woven (s w : Prop) : (grounds «rava» s w ∧ ¬grounds «rabbi-oshaya» s w) ↔ w ∧ ¬s := by
  have distinct : «rabbi-oshaya» ≠ «rava» := by decide
  unfold grounds at *
  grind

theorem underdetermined (s w : Prop) : (grounds «rava» s w ∨ grounds «rabbi-oshaya» s w) ∧ ¬(grounds «rava» s w ∧ grounds «rabbi-oshaya» s w) ↔ (s ↔ ¬w) := by
  have distinct : «rabbi-oshaya» ≠ «rava» := by decide
  unfold grounds at *
  grind

end Talmud.WovenBells
