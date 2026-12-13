import VerifiedTalmud.Catalog

namespace Talmud.TwilightJoining
open Catalog
set_option autoImplicit false

def permitted (p : Person) (t c : Prop) := p=«rav» ∧ (¬t ∨ c)

theorem conflict (t : Prop) : (permitted «rav» t True ∧ ¬ permitted «rav» t False) ↔ t := by
  unfold permitted at *
  grind

theorem attribution (t c d : Prop) (x : permitted «rav» t c) (y : ¬ permitted «rav» t d) : t ∧ c ∧ ¬d ∧ permitted «rav» False d := by
  unfold permitted at *
  grind

end Talmud.TwilightJoining
