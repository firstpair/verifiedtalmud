import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ExposedFlask
open Catalog

/- SOURCE: Chullin 9b:7–8.
MODELING: In the exposed flask case include the snake possibility given for Gamliel, separately from the weasel and nighttime dew. Model unsuitability alone. -/

def exposedFlask (p : Person) (weasel : Prop) (snake : Prop) (dew : Prop) := p=«rabban-gamliel» ∧ (weasel ∨ snake ∨ dew)

def attribution7 : List String := ["אמר", "רב", "אשי", "ת\"ש", "צלוחית", "שהניחה", "מגולה", "ובא", "ומצאה", "מכוסה", "טמאה", "שאני", "אומר", "אדם", "טמא", "נכנס", "לשם", "וכיסה"]

def participant (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((attribution7.drop 1).take 2 = ["רב", "אשי"]) else
  false

theorem criterion (weasel : Prop) (snake : Prop) (dew : Prop) : (participant «rav-ashi» = true) ∧
    (exposedFlask «rabban-gamliel» weasel snake dew ∧ ¬exposedFlask «rabban-gamliel» weasel False dew ↔ snake ∧ ¬weasel ∧ ¬dew) := by
  refine ⟨by decide, ?_⟩
  unfold exposedFlask at *
  grind

theorem consequence (weasel : Prop) (snake : Prop) (dew : Prop) : (participant «rav-ashi» = true) ∧
    (exposedFlask «rabban-gamliel» weasel snake dew ∧ ¬exposedFlask «rabban-gamliel» weasel snake False ↔ dew ∧ ¬weasel ∧ ¬snake) := by
  refine ⟨by decide, ?_⟩
  unfold exposedFlask at *
  grind

end Talmud.ExposedFlask
