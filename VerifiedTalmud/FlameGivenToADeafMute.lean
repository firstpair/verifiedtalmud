import VerifiedTalmud.Catalog
/-! 9b:12–15. Code each Amora by whether such a person is liable. Reish Lakish in the name of Ḥizkiya holds him liable for a flame, since its damage is evident; Rabbi Yoḥanan exempts him even for a flame. The first flag marks a hazard that becomes worse by itself, the second one that dies down when left. An ox tends to break loose and a pit to be uncovered, while a coal left alone dies out. -/
namespace Talmud.FlameGivenToADeafMute
open Catalog

def paragraph12 : List String := ["אלא", "בשור", "מותר", "ובור", "מגולה", "דכוותה", "גבי", "אש", "שלהבת", "מה", "שאין", "כן", "באש", "דפטור", "והא", "אמר", "ריש", "לקיש", "משמיה", "דחזקיה", "לא", "שנו", "אלא", "שמסר", "לו", "גחלת", "וליבה", "אבל", "שלהבת", "חייב", "מ\"ט", "דהא", "ברי", "הזיקא"]
def paragraph13 : List String := ["לעולם", "בשור", "קשור", "ובור", "מכוסה", "ודכוותה", "גבי", "אש", "גחלת", "ודקא", "אמרת", "מאי", "שנא", "הכא", "ומ\"ש", "הכא"]
def paragraph14 : List String := ["שור", "דרכיה", "לנתוקי", "בור", "דרכיה", "לנתורי", "גחלת", "כמה", "דשביק", "לה", "מעמיא", "עמיא", "ואזלא"]
def paragraph15 : List String := ["ולר'", "יוחנן", "דאמר", "אפילו", "מסר", "לו", "שלהבת", "נמי", "פטור", "דכוותה", "הכא", "בשור", "מותר", "ובור", "מגולה", "מ\"ש", "הכא", "ומ\"ש", "הכא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev liableForFlame (p : Person) : Bool := if p = «rabbi-shimon-b-lakish» then true else false
abbrev liableAfterHandover (worsensByItself diesOut : Bool) := worsensByItself && !diesOut

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 15).take 3 = ["אמר", "ריש", "לקיש"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 18).take 2 = ["משמיה", "דחזקיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 63).take 2 = ["ולר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 3 = ["אבל", "שלהבת", "חייב"]) ∧
    (liableForFlame «rabbi-shimon-b-lakish» = true ∧ liableForFlame «rabbi-yochanan-b-napacha» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 50).take 3 = ["שור", "דרכיה", "לנתוקי"]) ∧
    (liableAfterHandover true false = true ∧ liableAfterHandover w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.FlameGivenToADeafMute
