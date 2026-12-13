import VerifiedTalmud.Catalog

namespace Talmud.VisitorsRights
open Catalog
set_option autoImplicit false

/- Restrict to local authority to sell. Let visitors have an
   independent claim unless they attend under the founder's authority. -/
def controls (p : Person) (outsiders dependent : Prop) :=
  ¬outsiders ∨ (p = «rav-ashi» ∧ dependent)

theorem exception (o d : Prop) :
    controls «rav-ashi» o d ∧ ¬(¬o) ↔ o ∧ d := by
  unfold controls
  grind

theorem visitors_alone (f : Prop → Prop) :
    ¬∀ o d, controls «rav-ashi» o d ↔ f o := by
  intro h
  have a := h True True
  have b := h True False
  simp [controls] at a b
  exact b a

end Talmud.VisitorsRights
