import VerifiedTalmud.Catalog

namespace Talmud.SuccessiveEmigrationRules
open Catalog
set_option autoImplicit false

def prohibits (p : Person) (i b : Prop) := p=«shmuel-(amora)» ∧ (i ∨ b)

theorem each (i b : Prop) (k : ¬i) : (prohibits «shmuel-(amora)» i b ↔ b) ∧ (¬prohibits «shmuel-(amora)» i b → ¬b) := by
  unfold prohibits at *
  grind

theorem twoLegs : prohibits «shmuel-(amora)» True False ∧ prohibits «shmuel-(amora)» False True ∧ ¬prohibits «shmuel-(amora)» False False := by
  unfold prohibits at *
  grind

end Talmud.SuccessiveEmigrationRules
