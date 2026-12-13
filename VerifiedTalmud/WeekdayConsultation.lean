import VerifiedTalmud.Catalog

namespace Talmud.WeekdayConsultation
open Catalog
set_option autoImplicit false

def bar (p : Person) (s y d : Prop) := p=«rabbi-yose-b-chalafta» ∧ (d ∧ (s ∨ y))

theorem added (s d : Prop) : (bar «rabbi-yose-b-chalafta» s True d ∧ ¬ bar «rabbi-yose-b-chalafta» s False d) ↔ d ∧ ¬s := by
  unfold bar at *
  grind

theorem schedule (y d : Prop) : (bar «rabbi-yose-b-chalafta» True y d ∧ ¬bar «rabbi-yose-b-chalafta» False y d) ↔ d ∧ ¬y := by
  unfold bar at *
  grind

end Talmud.WeekdayConsultation
