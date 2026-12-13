import VerifiedTalmud.Catalog

namespace Talmud.LiquidTransmission
open Catalog
set_option autoImplicit false

def liquid (p : Person) (s t : Prop) := (p=«rav» ∧ ¬s ∨ p=«shmuel-(amora)» ∧ s) ∧ ¬t

theorem same (s t : Prop) : (liquid «rav» s t ∨ liquid «shmuel-(amora)» s t) ↔ ¬t := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold liquid at *
  grind

theorem recover (p : Person) (s t : Prop) (x : liquid p s t) : (s ↔ p=«shmuel-(amora)») ∧ (¬s ↔ p=«rav») := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold liquid at *
  grind

end Talmud.LiquidTransmission
