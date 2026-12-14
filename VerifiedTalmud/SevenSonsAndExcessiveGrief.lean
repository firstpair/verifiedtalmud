import VerifiedTalmud.Catalog
/-! 27b:14. The second flag marks grief beyond the measure. She had seven sons and one died. The story ends with the death of all of them and of the mother. -/
namespace Talmud.SevenSonsAndExcessiveGrief
open Catalog

def words : List String := ["ואמר", "רב", "יהודה", "אמר", "רב", "כל", "המתקשה", "על", "מתו", "יותר", "מדאי", "על", "מת", "אחר", "הוא", "בוכה", "ההיא", "איתתא", "דהות", "בשיבבותיה", "דרב", "הונא", "הוו", "לה", "שבעה", "בני", "מת", "חד", "מינייהו", "הוות", "קא", "בכיא", "ביתירתא", "עליה", "שלח", "לה", "רב", "הונא", "לא", "תעבדי", "הכי", "לא", "אשגחה", "ביה", "שלח", "לה", "אי", "צייתת", "מוטב", "ואי", "לא", "צבית", "זוודתא", "לאידך", "מית", "ומיתו", "כולהו", "לסוף", "אמר", "לה", "תימוש", "זוודתא", "לנפשיך", "ומיתא"]

abbrev weepsForAnother (mourns beyondMeasure : Bool) := mourns && beyondMeasure

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 4 = ["רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 2).take 4 = ["יהודה", "אמר", "רב", "כל"]) else
  if p = «rav-huna» then decide ((words.drop 20).take 2 = ["דרב", "הונא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 5).take 11 = ["כל", "המתקשה", "על", "מתו", "יותר", "מדאי", "על", "מת", "אחר", "הוא", "בוכה"]) ∧
    (weepsForAnother true x = true ↔ x = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (sons dead : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 22).take 4 = ["הוו", "לה", "שבעה", "בני"]) ∧
    (sons = 7 → dead = 1 → sons - dead = 6) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SevenSonsAndExcessiveGrief
