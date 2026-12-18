import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WorthyDoor
open Catalog
set_option autoImplicit false

def door (p : Person) (q m : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (q ∧ ¬m)

def attribution2 : List String := ["רבין", "ואביי", "הוו", "קא", "אזלי", "באורחא", "קדמיה", "חמריה", "דרבין", "לדאביי", "ולא", "אמר", "ליה", "ניזיל", "מר", "אמר", "מדסליק", "האי", "מרבנן", "ממערבא", "גס", "ליה", "דעתיה", "כי", "מטא", "לפתחא", "דבי", "כנישתא", "אמר", "ליה", "ניעל", "מר", "אמר", "ליה", "ועד", "השתא", "לאו", "מר", "אנא", "אמר", "ליה", "הכי", "אמר", "רבי", "יוחנן", "אין", "מכבדין", "אלא", "בפתח", "שיש", "בה", "מזוזה"]

def participant (p : Person) : Bool :=
  if p = «ravin» then decide ((attribution2.drop 0).take 1 = ["רבין"]) else
  if p = «abaye» then decide ((attribution2.drop 1).take 1 = ["ואביי"]) else
  false

theorem repair (q m : Prop) (h : door «rabbi-yochanan-b-napacha» q m) : (participant «ravin» = true ∧
     participant «abaye» = true) ∧
    (¬(q → m) ∧ ¬(m ↔ q)) := by
  refine ⟨by decide, ?_⟩
  unfold door at *
  grind

theorem agreement (q m : Prop) (h : m → q) : (participant «ravin» = true ∧
     participant «abaye» = true) ∧
    (¬door «rabbi-yochanan-b-napacha» q m ↔ (q ↔ m)) := by
  refine ⟨by decide, ?_⟩
  unfold door at *
  grind

end Talmud.WorthyDoor
