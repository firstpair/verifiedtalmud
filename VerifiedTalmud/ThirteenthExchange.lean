import VerifiedTalmud.Catalog

namespace Talmud.ThirteenthExchange
open Catalog
set_option autoImplicit false

def dates (p : Person) (t e u : Prop) := p=«rav-zera» ∧ (t ∧ (e → (t ↔ u)))

theorem distinguish (t e u : Prop) (x : dates «rav-zera» t e u) : (¬u → ¬e) ∧ (e → u) := by
  unfold dates at *
  grind

theorem limits (t e u : Prop) (x : dates «rav-zera» t e u) : dates «rav-zera» t False (¬u) ∧ (dates «rav-zera» t True u ↔ u) := by
  unfold dates at *
  grind

end Talmud.ThirteenthExchange
