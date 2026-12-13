import VerifiedTalmud.Catalog

namespace Talmud.DebtPeruta
open Catalog
set_option autoImplicit false

def reckoning (p : Person) (f v : Prop) := p=«king-david» ∧ f ∧ v ∨ p=«king-saul» ∧ (¬f ∨ ¬v)

theorem focus (f v : Prop) (x : reckoning «king-saul» f v) (y : f) : ¬v ∧ ¬reckoning «king-david» f v := by
  have distinct : «king-david» ≠ «king-saul» := by decide
  unfold reckoning at *
  grind

theorem value (f v : Prop) (x : v) : (reckoning «king-saul» f v ↔ ¬f) ∧ (reckoning «king-david» f v ↔ f) := by
  have distinct : «king-david» ≠ «king-saul» := by decide
  unfold reckoning at *
  grind

end Talmud.DebtPeruta
