import VerifiedTalmud.Catalog

namespace Talmud.SubstitutionAndRelease
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 5:1:10–11.
MODELING: Separate direct petition from the indirect loss of consecration after release of a nazir vow. Johanan reports the common restriction together with the schools' dispute. -/

def petition (p : Person) (substitution : Prop) (dedication : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬substitution ∧ dedication

def indirect (vowReleased : Prop) := vowReleased

theorem noDirectRemedy (substitution : Prop) (dedication : Prop) (vowReleased : Prop) : indirect vowReleased ∧ ¬petition «rabbi-yochanan-b-napacha» substitution dedication ↔ vowReleased ∧ (substitution ∨ ¬dedication) := by
  unfold petition indirect at *
  grind

theorem differentQuestions (vowReleased : Prop) : vowReleased → indirect vowReleased ∧ petition «rabbi-yochanan-b-napacha» False True ∧ ¬petition «rabbi-yochanan-b-napacha» True False := by
  unfold petition indirect at *
  grind

end Talmud.SubstitutionAndRelease
