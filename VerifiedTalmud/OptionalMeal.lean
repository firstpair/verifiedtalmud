import VerifiedTalmud.Catalog

namespace Talmud.OptionalMeal
open Catalog
set_option autoImplicit false

def feast (p : Person) (o n d : Prop) := p=«rav» ∧ ((o → ¬d) ∧ (n → ¬d))

theorem alternative (o n d : Prop) (h : feast «rav» o n d) (x : o) : ¬d ∧ feast «rav» o False d := by
  unfold feast at *
  grind

theorem nondiagnostic (o d : Prop) : (feast «rav» o False d ∧ feast «rav» o True d) ↔ ¬d := by
  unfold feast at *
  grind

end Talmud.OptionalMeal
