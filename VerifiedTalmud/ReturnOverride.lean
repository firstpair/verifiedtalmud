import VerifiedTalmud.Catalog

namespace Talmud.ReturnOverride
open Catalog
set_option autoImplicit false

def retain (p : Person) (a b : Prop) := p=«rabbi-pinchas-b-yair» ∧ (a ∧ ¬b)

theorem exception (a b : Prop) : (a ∧ ¬retain «rabbi-pinchas-b-yair» a b) ↔ a ∧ b := by
  unfold retain at *
  grind

theorem priority (a b : Prop) : (retain «rabbi-pinchas-b-yair» a b ↔ retain «rabbi-pinchas-b-yair» True b) ↔ a ∨ b := by
  unfold retain at *
  grind

end Talmud.ReturnOverride
