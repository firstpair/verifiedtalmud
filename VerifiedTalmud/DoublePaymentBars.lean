import VerifiedTalmud.Catalog

namespace Talmud.DoublePaymentBars
open Catalog
set_option autoImplicit false

def blocks (p : Person) (f m : Prop) := p=«rabbi-yochanan-b-napacha» ∧ f ∨ p=«rav-sheshet» ∧ m

theorem different (f m : Prop) : ¬(blocks «rabbi-yochanan-b-napacha» f m ↔ blocks «rav-sheshet» f m) ↔ ¬(f ↔ m) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav-sheshet» := by decide
  unfold blocks at *
  grind

theorem survival (f m : Prop) : (¬blocks «rabbi-yochanan-b-napacha» f m ∧ ¬blocks «rav-sheshet» f m) ↔ ¬(f ∨ m) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav-sheshet» := by decide
  unfold blocks at *
  grind

end Talmud.DoublePaymentBars
