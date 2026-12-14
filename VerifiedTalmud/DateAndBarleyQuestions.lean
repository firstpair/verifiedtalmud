import VerifiedTalmud.Catalog
/-! 79a:1. Two concern the husk and two the moisture. Number the date-bulk question 1 and the barley-grain question 2. -/
namespace Talmud.DateAndBarleyQuestions
open Catalog

def words : List String := ["ככותבת", "שאמרו", "בגרעינתה", "או", "בלא", "גרעינתה", "בעי", "רב", "אשי", "עצם", "כשעורה", "בקליפתה", "או", "בלא", "קליפתה", "בלחה", "או", "ביבשה", "רב", "אשי", "לא", "מבעיא", "ליה", "הא", "דרב", "פפא", "גסה", "איתמר", "כל", "כמה", "דגסה", "רב", "פפא", "לא", "מבעיא", "ליה", "הא", "דרב", "אשי", "לחה", "שבולת", "מיקרי", "שלא", "בקליפתה", "אושלא", "מיקרי"]

abbrev topic (p : Person) : Nat := if p = «rav-pappa» then 1 else if p = «rav-ashi» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 6).take 3 = ["בעי", "רב", "אשי"]) else
  if p = «rav-pappa» then decide ((words.drop 24).take 2 = ["דרב", "פפא"]) else
  false

theorem textualCase (husk moisture : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 11).take 7 = ["בקליפתה", "או", "בלא", "קליפתה", "בלחה", "או", "ביבשה"]) ∧
    (husk = 2 → moisture = 2 → husk + moisture = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 18).take 8 = ["רב", "אשי", "לא", "מבעיא", "ליה", "הא", "דרב", "פפא"]) ∧
    (topic «rav-pappa» = 1 ∧ topic «rav-ashi» = 2 ∧ topic «rav-pappa» ≠ topic «rav-ashi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DateAndBarleyQuestions
