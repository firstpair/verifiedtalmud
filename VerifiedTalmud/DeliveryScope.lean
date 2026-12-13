import VerifiedTalmud.Catalog

namespace Talmud.DeliveryScope
open Catalog
set_option autoImplicit false

def stated (p : Person) (g : Prop) := p=«rav» ∧ g ∨ p=«shmuel-(amora)»

theorem coverage (g : Prop) : stated «shmuel-(amora)» g ∧ ¬stated «rav» g ↔ ¬g := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold stated at *
  grind

theorem both (p : Person) : stated p True ∧ stated p False ↔ p=«shmuel-(amora)» := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold stated at *
  grind

end Talmud.DeliveryScope
