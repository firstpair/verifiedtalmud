import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3a:4–7. The flags record a height above twenty cubits and the presence of a cornice. Rav’s reply is that the baraitot already conflict with each other, so the matter is a dispute of tannaim. -/
namespace Talmud.CorniceOverTwentyCubits
open Catalog

def paragraph4 : List String := ["אלמה", "אמר", "רבי", "אילעא", "אמר", "רב", "רחבה", "ד'", "אע\"פ", "שאינה", "בריאה", "ואם", "יש", "לה", "אמלתרא", "אפי'", "גבוהה", "יותר", "מעשרים", "אמה", "אינו", "צריך", "למעט"]
def paragraph5 : List String := ["אמר", "רב", "יוסף", "אמלתרא", "מתניתא", "היא", "מאן", "קתני", "לה"]
def paragraph6 : List String := ["אמר", "אביי", "והא", "חמא", "בריה", "דרבה", "בר", "אבוה", "קתני", "לה", "ותיהוי", "אמלתרא", "מתניתא", "ותיקשי", "לרב"]
def paragraph7 : List String := ["אמר", "לך", "רב", "דל", "אנא", "מהכא", "מתנייתא", "מי", "לא", "קשיין", "אהדדי", "אלא", "מאי", "אית", "לך", "למימר", "תנאי", "היא", "לדידי", "נמי", "תנאי", "היא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev mustLower (tall cornice : Bool) := tall && !cornice
abbrev refuted (tannaiticDispute : Bool) := !tannaiticDispute

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 3 = ["אילעא", "אמר", "רב"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 25).take 1 = ["יוסף"]) else
  if p = «abaye» then decide ((words.drop 33).take 1 = ["אביי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-ilaa» then decide ((paragraph4.drop 2).take 2 = ["רבי", "אילעא"]) else
  if p = «rav-hama-son-of-rabba-b-avuh» then decide ((paragraph6.drop 3).take 5 = ["חמא", "בריה", "דרבה", "בר", "אבוה"]) else
  false

theorem textualCase (t c : Bool) :
    (participant «rabbi-ilaa» = true ∧
     participant «rav-hama-son-of-rabba-b-avuh» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 16).take 7 = ["גבוהה", "יותר", "מעשרים", "אמה", "אינו", "צריך", "למעט"]) ∧
    (mustLower t c = true ↔ t = true ∧ c = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> decide

theorem consequence (d : Bool) :
    (participant «rabbi-ilaa» = true ∧
     participant «rav-hama-son-of-rabba-b-avuh» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 63).take 6 = ["תנאי", "היא", "לדידי", "נמי", "תנאי", "היא"]) ∧
    (refuted d = false ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.CorniceOverTwentyCubits
