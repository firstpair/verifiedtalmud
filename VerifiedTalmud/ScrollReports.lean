import VerifiedTalmud.Catalog

namespace Talmud.ScrollReports
open Catalog

/- SOURCE: Bava Kamma 114b:32.
MODELING: Yohanan’s strengthened report requirement. This isolates the evidentiary objection about kinds of property. -/

def response (p : Person) (utensils : Prop) (scrolls : Prop) := p=«rabbi-yochanan-b-napacha» ∧ utensils ∧ scrolls

theorem unresolvedKind (utensils : Prop) (scrolls : Prop) : utensils → (¬response «rabbi-yochanan-b-napacha» utensils scrolls ↔ ¬scrolls) := by
  unfold response at *
  grind

theorem oppositeOmission (scrolls : Prop) : scrolls → ¬response «rabbi-yochanan-b-napacha» False scrolls ∧ response «rabbi-yochanan-b-napacha» True scrolls := by
  unfold response at *
  grind

end Talmud.ScrollReports
