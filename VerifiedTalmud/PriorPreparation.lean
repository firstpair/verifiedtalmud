import VerifiedTalmud.Catalog

namespace Talmud.PriorPreparation
open Catalog
set_option autoImplicit false

def override (p : Person) (e f : Prop) := p=«rabbi-akiva» ∧ (e → ¬f)

theorem contrast (e f g : Prop) (x : override «rabbi-akiva» e f) (y : override «rabbi-akiva» True g) (q : f) : ¬e ∧ ¬g ∧ ¬(f ↔ g) := by
  unfold override at *
  grind

theorem scope (f : Prop) : (override «rabbi-akiva» False f ∧ override «rabbi-akiva» True f) ↔ ¬f := by
  unfold override at *
  grind

end Talmud.PriorPreparation
