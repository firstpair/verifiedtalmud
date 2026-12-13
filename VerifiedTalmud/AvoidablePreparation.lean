import VerifiedTalmud.Catalog

namespace Talmud.AvoidablePreparation
open Catalog

/- SOURCE: Shabbat 134a:9–10.
MODELING: For Yosef’s two replies distinguish another available mode from the possibility of prior preparation. Interpret each pair only in relation to its own stated ground. -/

def comparison (p : Person) (alternative : Prop) (advance : Prop) (firstAllowed : Prop) (secondAllowed : Prop) := p=«rav-yosef-b-chiyya» ∧ (firstAllowed ↔ ¬alternative) ∧ (secondAllowed ↔ ¬advance)

theorem differentVerdicts (alternative : Prop) (advance : Prop) (firstAllowed : Prop) (secondAllowed : Prop) : comparison «rav-yosef-b-chiyya» alternative advance firstAllowed secondAllowed → (¬(firstAllowed ↔ secondAllowed) ↔ ¬(alternative ↔ advance)) := by
  unfold comparison at *
  grind

theorem strictlyOneRoute (alternative : Prop) (advance : Prop) (firstAllowed : Prop) (secondAllowed : Prop) : comparison «rav-yosef-b-chiyya» alternative advance firstAllowed secondAllowed → ¬alternative → advance → firstAllowed ∧ ¬secondAllowed ∧ ¬(firstAllowed → secondAllowed) := by
  unfold comparison at *
  grind

end Talmud.AvoidablePreparation
