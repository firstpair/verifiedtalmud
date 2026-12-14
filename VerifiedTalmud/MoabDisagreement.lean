import VerifiedTalmud.Catalog

namespace Talmud.MoabDisagreement
open Catalog
set_option autoImplicit false

def reading (p : Person) (r : Prop) := p=«rav» ∧ r ∨ p=«shmuel-(amora)» ∧ ¬r

theorem undetermined (r : Prop) : (reading «rav» r ∨ reading «shmuel-(amora)» r) ∧ ¬(reading «rav» r ∧ reading «shmuel-(amora)» r) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold reading at *
  grind

theorem exchange (r s : Prop) (h : reading «rav» r ↔ reading «shmuel-(amora)» s) : (s ↔ ¬r) ∧ (reading «shmuel-(amora)» r ↔ reading «rav» s) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold reading at *
  grind

end Talmud.MoabDisagreement
