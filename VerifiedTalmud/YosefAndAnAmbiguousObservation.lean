import VerifiedTalmud.Catalog
/-! 22b:8–9. Treat food and the alternative cause as sufficient for following. Varying the alternative changes what is seen exactly when food is absent. Even an observer who knows whether food was offered and sees whether the animal follows cannot always recover whether another cause was present. -/
namespace Talmud.YosefAndAnAmbiguousObservation
open Catalog

def paragraph8 : List String := ["אלא", "הא", "דתני", "רב", "יוסף", "ארמלתא", "לא", "תרבי", "כלבא", "ולא", "תשרי", "בר", "בי", "רב", "באושפיזא", "בשלמא", "בר", "בי", "רב", "צניע", "לה", "אלא", "כלבא", "כיון", "דמיגרה", "בה", "מרתתא"]
def paragraph9 : List String := ["כיון", "דכי", "שדיא", "ליה", "אומצא", "ומסריך", "אבתרה", "מימר", "אמרי", "אינשי", "האי", "דמסריך", "אבתרה", "משום", "אומצא", "דקא", "מסריך"]

def words : List String := paragraph8 ++ paragraph9
def follows (other food : Bool) := other || food

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (food : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 27).take 7 = ["כיון", "דכי", "שדיא", "ליה", "אומצא", "ומסריך", "אבתרה"] ∧
     (words.drop 40).take 4 = ["משום", "אומצא", "דקא", "מסריך"]) ∧
    (follows true food ≠ follows false food ↔ food = false) := by
  refine ⟨by decide, ?_⟩
  cases food <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 34).take 3 = ["מימר", "אמרי", "אינשי"] ∧
     (words.drop 40).take 4 = ["משום", "אומצא", "דקא", "מסריך"]) ∧
    (¬ ∃ f : Bool → Bool → Bool, ∀ x y, f y (follows x y) = x) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h true true).symm.trans (h false true); contradiction

end Talmud.YosefAndAnAmbiguousObservation
