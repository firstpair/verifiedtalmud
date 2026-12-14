import VerifiedTalmud.Catalog
/-! 21a:23–24. The second flag marks the daughter of a beautiful captive. Each lack, of royal birth or of modesty, adds one to the exposure. Every case is at least as exposed as a modest daughter of a king. -/
namespace Talmud.TamarsFence
open Catalog

def paragraph23 : List String := ["איני", "והא", "דרש", "רבא", "מאי", "דכתיב", "(יחזקאל", "טז,", "יד)", "ויצא", "לך", "שם", "בגוים", "ביפיך", "שאין", "להן", "לבנות", "ישראל", "לא", "שער", "בית", "השחי", "ולא", "בית", "הערוה", "שאני", "תמר", "דבת", "יפת", "תואר", "הואי"]
def paragraph24 : List String := ["(שמואל", "ב", "יג,", "יט)", "ותקח", "תמר", "אפר", "על", "ראשה", "(ואת", "כתונת)", "הפסים", "אשר", "עליה", "קרעה", "תנא", "משמיה", "דר'", "יהושע", "בן", "קרחה", "גדר", "גדול", "גדרה", "תמר", "באותה", "שעה", "אמרו", "לבנות", "מלכים", "כך", "לבנות", "הדיוטות", "על", "אחת", "כמה", "וכמה", "אם", "לצנועות", "כך", "לפרוצות", "על", "אחת", "כמה", "וכמה", "אמר", "רב", "יהודה", "אמר", "רב", "באותה", "שעה", "גזרו"]

def words : List String := paragraph23 ++ paragraph24
abbrev hasHair (israelite motherCaptive : Bool) := !israelite || motherCaptive
abbrev exposure (kingsDaughter modest : Bool) : Nat := (if kingsDaughter then 0 else 1) + (if modest then 0 else 1)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 2 = ["דרש", "רבא"]) else
  if p = «tamar-(absalom)» then decide ((words.drop 26).take 1 = ["תמר"]) else
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 49).take 3 = ["יהושע", "בן", "קרחה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 77).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 76).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «tamar-(absalom)» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 25).take 6 = ["שאני", "תמר", "דבת", "יפת", "תואר", "הואי"]) ∧
    (hasHair true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (k m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «tamar-(absalom)» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 68).take 8 = ["אם", "לצנועות", "כך", "לפרוצות", "על", "אחת", "כמה", "וכמה"]) ∧
    (exposure true true ≤ exposure k m) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases m <;> decide

end Talmud.TamarsFence
