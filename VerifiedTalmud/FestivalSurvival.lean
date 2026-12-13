import VerifiedTalmud.Catalog

namespace Talmud.FestivalSurvival
open Catalog
set_option autoImplicit false

def calendar (p : Person) (a e o : Prop) := p=«rabbi-abba» ∧ ((o ↔ ¬a ∨ e))

theorem exception (a e o : Prop) (x : calendar «rabbi-abba» a e o) (q : a) : (o ↔ e) ∧ ¬calendar «rabbi-abba» a (¬e) o := by
  unfold calendar at *
  grind

theorem inconclusive (e o : Prop) : (calendar «rabbi-abba» True e o ∧ calendar «rabbi-abba» False e o) ↔ e ∧ o := by
  unfold calendar at *
  grind

end Talmud.FestivalSurvival
