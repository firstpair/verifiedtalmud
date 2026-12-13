import VerifiedTalmud.Catalog

namespace Talmud.RenewedBread
open Catalog
set_option autoImplicit false

def days (p : Person) (a b s : Prop) := p=«shmuel-(amora)» ∧ (b → a ∧ s)

theorem paths (a b c s : Prop) (x : days «shmuel-(amora)» a b s) (y : days «shmuel-(amora)» b c s) : days «shmuel-(amora)» a c s ∧ (¬a → ¬b ∧ ¬c) := by
  unfold days at *
  grind

theorem replacement (a b : Prop) : (days «shmuel-(amora)» a b False ↔ ¬b) ∧ (days «shmuel-(amora)» a b True ↔ (b → a)) := by
  unfold days at *
  grind

end Talmud.RenewedBread
