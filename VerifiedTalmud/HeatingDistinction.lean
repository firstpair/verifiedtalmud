import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HeatingDistinction
open Catalog

/- SOURCE: Shabbat 134b:14–16.
MODELING: Abstract Yosef’s objection as requiring equal preparation timing for an analogy. PriorHeating and caseHeating mark pre-Sabbath preparation for precedent and disputed case respectively. No practical ruling. -/

def condition (p : Person) (priorHeating : Prop) (caseHeating : Prop) (comparable : Prop) := p=«rav-yosef-b-chiyya» ∧ (comparable → (priorHeating ↔ caseHeating))

def attribution14 : List String := ["אמר", "להו", "ההוא", "מרבנן", "ורבי", "יעקב", "שמיה", "מסתברא", "הרחצת", "כל", "גופו", "דאי", "ס\"ד", "הרחצת", "מילה", "מי", "גרע", "מחמין", "על", "גבי", "מכה", "דאמר", "רב", "אין", "מונעין", "חמין", "ושמן", "מעל", "גבי", "מכה", "בשבת"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yaakov-shabbat-134b» then decide ((attribution14.drop 4).take 3 = ["ורבי", "יעקב", "שמיה"]) else
  if p = «rav» then decide ((attribution14.drop 21).take 2 = ["דאמר", "רב"]) else
  false

theorem basisForObjection (priorHeating : Prop) (caseHeating : Prop) (comparable : Prop) : (participant «rabbi-yaakov-shabbat-134b» = true ∧
     participant «rav» = true) ∧
    (priorHeating → ¬caseHeating → condition «rav-yosef-b-chiyya» priorHeating caseHeating comparable → ¬comparable) := by
  refine ⟨by decide, ?_⟩
  unfold condition at *
  grind

theorem insufficientResponse (priorHeating : Prop) : (participant «rabbi-yaakov-shabbat-134b» = true ∧
     participant «rav» = true) ∧
    (condition «rav-yosef-b-chiyya» priorHeating priorHeating True ∧ condition «rav-yosef-b-chiyya» priorHeating priorHeating False) := by
  refine ⟨by decide, ?_⟩
  unfold condition at *
  grind

end Talmud.HeatingDistinction
