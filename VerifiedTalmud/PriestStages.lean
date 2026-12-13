import VerifiedTalmud.Catalog

namespace Talmud.PriestStages
open Catalog
set_option autoImplicit false

def ordinary (p : Person) (b : Prop) := p=«rav» ∨ (p=«shmuel-(amora)» ∧ ¬b)

theorem divide (b : Prop) : (ordinary «rav» b ∧ ¬ordinary «shmuel-(amora)» b) ↔ b := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold ordinary at *
  grind

theorem sequence : ordinary «rav» True ∧ ordinary «rav» False ∧ ¬ordinary «shmuel-(amora)» True ∧ ordinary «shmuel-(amora)» False := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold ordinary at *
  grind

end Talmud.PriestStages
