import VerifiedTalmud.Catalog

namespace Talmud.AgeWording
open Catalog
set_option autoImplicit false

def wording (p : Person) (m y a : Prop) := p=«rabbi-meir» ∧ (¬a ∧ (¬m ∨ y))

theorem gap (y a : Prop) : (wording «rabbi-meir» False y a ∧ ¬wording «rabbi-meir» True y a) ↔ ¬a ∧ ¬y := by
  unfold wording at *
  grind

theorem agreement (y a : Prop) (x : a → y) : (wording «rabbi-meir» False y a ↔ wording «rabbi-meir» True y a) ↔ y := by
  unfold wording at *
  grind

end Talmud.AgeWording
