import VerifiedTalmud.Catalog

namespace Talmud.ComingGoing
open Catalog
set_option autoImplicit false

def supervision (p : Person) (s e : Prop) := (p=«rava» ∧ (s ∨ e)) ∨ (p=«abaye» ∧ s)

theorem divide (s e : Prop) : (supervision «rava» s e ∧ ¬supervision «abaye» s e) ↔ ¬s ∧ e := by
  have distinct : «rava» ≠ «abaye» := by decide
  unfold supervision at *
  grind

theorem indication (s e : Prop) (x : supervision «abaye» s e) : supervision «rava» s False ∧ supervision «rava» s True := by
  have distinct : «rava» ≠ «abaye» := by decide
  unfold supervision at *
  grind

end Talmud.ComingGoing
