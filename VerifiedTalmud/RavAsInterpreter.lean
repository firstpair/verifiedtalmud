import VerifiedTalmud.Catalog
/-! 20b:5–6. Give each explanation a flag for reading the phrase as the call of a man. Record Rav’s own report. Rabbi Sheila, his host, is not linked because the catalog has two close entries. -/
namespace Talmud.RavAsInterpreter
open Catalog

def paragraph5 : List String := ["רב", "איקלע", "לאתריה", "דרבי", "שילא", "לא", "הוה", "אמורא", "למיקם", "עליה", "דרבי", "שילא", "קם", "רב", "עליה", "וקא", "מפרש", "מאי", "קריאת", "הגבר", "קרא", "גברא", "אמר", "ליה", "רבי", "שילא", "ולימא", "מר", "קרא", "תרנגולא", "א\"ל", "אבוב", "לחרי", "זמר", "לגרדאי", "לא", "מקבלוה", "מיניה"]
def paragraph6 : List String := ["כי", "הוה", "קאימנא", "עליה", "דר'", "חייא", "ומפרישנא", "מאי", "קריאת", "הגבר", "קרא", "גברא", "ולא", "אמר", "לי", "ולא", "מידי", "ואת", "אמרת", "לי", "אימא", "קרא", "תרנגולא", "א\"ל", "מר", "ניהו", "רב", "נינח", "מר", "א\"ל", "אמרי", "אינשי", "אי", "תגרת", "ליה", "פוץ", "עמריה", "איכא", "דאמרי", "הכי", "א\"ל", "מעלין", "בקדש", "ולא", "מורידין"]

def words : List String := paragraph5 ++ paragraph6
abbrev differ (a b : Bool) := a != b
abbrev stoodBefore (p : Person) : Option Person := if p = «rav» then some «rabbi-chiyya» else none

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 12).take 2 = ["קם", "רב"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 43).take 1 = ["חייא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 20).take 2 = ["קרא", "גברא"] ∧
     (words.drop 26).take 4 = ["ולימא", "מר", "קרא", "תרנגולא"]) ∧
    (differ a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 38).take 6 = ["כי", "הוה", "קאימנא", "עליה", "דר'", "חייא"]) ∧
    (stoodBefore «rav» = some «rabbi-chiyya») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavAsInterpreter
