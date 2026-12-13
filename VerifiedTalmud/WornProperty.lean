import VerifiedTalmud.Catalog

namespace Talmud.WornProperty
open Catalog
set_option autoImplicit false

def awards (p : Person) (e s a u z : Prop) := p=«rav-pappa» ∧ ((s ∧ ¬u ∧ z) ∨ (¬s ∧ (u ↔ e ∨ a) ∧ (z ↔ e)))

theorem identify (e s a : Prop) : awards «rav-pappa» e s a False True ↔ s := by
  unfold awards at *
  grind

theorem reverse (e s a : Prop) : awards «rav-pappa» e s a True False ↔ ¬s ∧ ¬e ∧ a := by
  unfold awards at *
  grind

end Talmud.WornProperty
