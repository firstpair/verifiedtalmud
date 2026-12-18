import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AvoidablePreparation
open Catalog

/- SOURCE: Shabbat 134a:9–10.
MODELING: For Yosef’s two replies distinguish another available mode from the possibility of prior preparation. Interpret each pair only in relation to its own stated ground. -/

def comparison (p : Person) (alternative : Prop) (advance : Prop) (firstAllowed : Prop) (secondAllowed : Prop) := p=«rav-yosef-b-chiyya» ∧ (firstAllowed ↔ ¬alternative) ∧ (secondAllowed ↔ ¬advance)

def attribution9 : List String := ["א\"ל", "אביי", "לרב", "יוסף", "מ\"ש", "מבישרא", "אגומרי", "א\"ל", "התם", "לא", "אפשר", "הכא", "אפשר"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution9.drop 0).take 2 = ["א\"ל", "אביי"]) else
  false

theorem differentVerdicts (alternative : Prop) (advance : Prop) (firstAllowed : Prop) (secondAllowed : Prop) : (participant «abaye» = true) ∧
    (comparison «rav-yosef-b-chiyya» alternative advance firstAllowed secondAllowed → (¬(firstAllowed ↔ secondAllowed) ↔ ¬(alternative ↔ advance))) := by
  refine ⟨by decide, ?_⟩
  unfold comparison at *
  grind

theorem strictlyOneRoute (alternative : Prop) (advance : Prop) (firstAllowed : Prop) (secondAllowed : Prop) : (participant «abaye» = true) ∧
    (comparison «rav-yosef-b-chiyya» alternative advance firstAllowed secondAllowed → ¬alternative → advance → firstAllowed ∧ ¬secondAllowed ∧ ¬(firstAllowed → secondAllowed)) := by
  refine ⟨by decide, ?_⟩
  unfold comparison at *
  grind

end Talmud.AvoidablePreparation
