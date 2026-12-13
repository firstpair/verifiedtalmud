import VerifiedTalmud.Catalog

namespace Talmud.StatusDirection
open Catalog
set_option autoImplicit false

def same (p : Person) (a b : Prop) := (p=«rav-chisda» ∧ a) ∨ (p=«rabbi-chanina-b-chama» ∧ b)

theorem direction (a b : Prop) : (same «rav-chisda» a b ↔ same «rabbi-chanina-b-chama» a b) ↔ (a ↔ b) := by
  have distinct : «rav-chisda» ≠ «rabbi-chanina-b-chama» := by decide
  unfold same at *
  grind

theorem remnant : same «rabbi-chanina-b-chama» False True ∧ ¬same «rav-chisda» False True := by
  have distinct : «rav-chisda» ≠ «rabbi-chanina-b-chama» := by decide
  unfold same at *
  grind

end Talmud.StatusDirection
