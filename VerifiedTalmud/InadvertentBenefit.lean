import VerifiedTalmud.Catalog

namespace Talmud.InadvertentBenefit
open Catalog
set_option autoImplicit false

def charge (p : Person) (s b d : Prop) := p=«shmuel-(amora)» ∧ ((s ∧ d) ∨ (¬s ∧ b))

theorem benefit (s b : Prop) : charge «shmuel-(amora)» s b False ↔ b ∧ ¬s := by
  unfold charge at *
  grind

theorem criterion (b d : Prop) : (charge «shmuel-(amora)» True b d ↔ charge «shmuel-(amora)» False b d) ↔ (b ↔ d) := by
  unfold charge at *
  grind

end Talmud.InadvertentBenefit
