import VerifiedTalmud.Catalog
/-! 28b:4–6. Rav Yosef says it is a woman’s offering and Rav Pappa a bird sin-offering; neither requires laying of hands. With a bill of divorce there is no alternative; with teruma there is, so the rule would not be inferred unless taught. -/
namespace Talmud.OfferingSentFromOverseas
open Catalog

def paragraph4 : List String := ["השולח", "חטאתו", "ממדינת", "הים", "וכו':", "והא", "בעינא", "סמיכה", "אמר", "רב", "יוסף", "בקרבן", "נשים", "רב", "פפא", "אמר", "בחטאת", "העוף"]
def paragraph5 : List String := ["וצריכא", "דאי", "אשמועינן", "גט", "משום", "דלא", "אפשר", "אבל", "תרומה", "דאפשר", "אימא", "לא"]
def paragraph6 : List String := ["ואי", "אשמועינן", "תרומה", "דזמנין", "דלא", "אפשר", "אבל", "חטאת", "העוף", "מספיקא", "לא", "ליעול", "חולין", "לעזרה", "צריכא:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev needsHandLaying (womansOffering birdOffering : Bool) := !womansOffering && !birdOffering
abbrev presumedAlive (noAlternative taughtExpressly : Bool) := noAlternative || taughtExpressly

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 8).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «rav-pappa» then decide ((words.drop 13).take 3 = ["רב", "פפא", "אמר"]) else
  false

theorem textualCase (w b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 5).take 3 = ["והא", "בעינא", "סמיכה"] ∧
     (words.drop 11).take 2 = ["בקרבן", "נשים"] ∧
     (words.drop 16).take 2 = ["בחטאת", "העוף"]) ∧
    (needsHandLaying w b = true ↔ w = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases b <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 19).take 11 = ["דאי", "אשמועינן", "גט", "משום", "דלא", "אפשר", "אבל", "תרומה", "דאפשר", "אימא", "לא"]) ∧
    (presumedAlive false t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.OfferingSentFromOverseas
