import VerifiedTalmud.Catalog

namespace Talmud.SunRestriction
open Catalog
set_option autoImplicit false

def salt (p : Person) (i f o : Prop) := p=«rabbi-yishmael-b-yohanan-b-berokah» ∧ (i ∧ f ∧ o)

theorem incense (i f o : Prop) : (salt «rabbi-yishmael-b-yohanan-b-berokah» i f True ∧ ¬ salt «rabbi-yishmael-b-yohanan-b-berokah» i f o) ↔ i ∧ f ∧ ¬o := by
  unfold salt at *
  grind

theorem independent (i f o : Prop) : ((salt «rabbi-yishmael-b-yohanan-b-berokah» True f o ∨ salt «rabbi-yishmael-b-yohanan-b-berokah» i True o) ∧ ¬ salt «rabbi-yishmael-b-yohanan-b-berokah» i f o) ↔ o ∧ ¬(i ↔ f) := by
  unfold salt at *
  grind

end Talmud.SunRestriction
