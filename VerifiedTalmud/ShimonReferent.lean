import VerifiedTalmud.Catalog

namespace Talmud.ShimonReferent
open Catalog
set_option autoImplicit false

def candidate (p : Person) (m b : Prop) := p=«shmuel-(amora)» ∧ (m ∨ b) ∧ ¬(m ∧ b)

theorem elimination (m b : Prop) (x : candidate «shmuel-(amora)» m b) (h : ¬m) : b ∧ ¬candidate «shmuel-(amora)» b b := by
  unfold candidate at *
  grind

theorem uniqueness (m b : Prop) (x : candidate «shmuel-(amora)» m b) : (b → ¬m) ∧ (¬b ↔ m) := by
  unfold candidate at *
  grind

end Talmud.ShimonReferent
