import VerifiedTalmud.Catalog

namespace Talmud.FestivalFuel
open Catalog

/- SOURCE: Beitzah 33a:6–7.
MODELING: Rava distinguishes whole utensils from fragments for fuel. Model a break during the festival with no independent preparation of the resulting pieces. -/

def festivalFuel (p : Person) (wholeBefore : Prop) (broke : Prop) := p=rava ∧ (wholeBefore ∧ ¬broke)

theorem criterion (wholeBefore : Prop) (broke : Prop) : festivalFuel rava wholeBefore False ∧ ¬festivalFuel rava wholeBefore broke ↔ wholeBefore ∧ broke := by
  unfold festivalFuel at *
  grind

theorem consequence (wholeBefore : Prop) (broke : Prop) (other : Prop) : festivalFuel rava wholeBefore (broke ∨ other) ↔ festivalFuel rava wholeBefore broke ∧ festivalFuel rava wholeBefore other := by
  unfold festivalFuel at *
  grind

end Talmud.FestivalFuel
