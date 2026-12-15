import VerifiedTalmud.Catalog
/-! 47a:25–26. First flag: Rabbi Yehuda’s view (else Rabbi Yose’s); second: the priest can find a place to study in the land. Rabbi Yehuda forbids him then; Rabbi Yose permits even then. Flags as before: for Rabbi Yose (rabbi-yose-b-chalafta) he may leave even when a place to study is found. -/
namespace Talmud.PriestLeavingTheLandToStudy
open Catalog

def paragraph25 : List String := ["ומטמא", "לישא", "אשה", "וללמוד", "תורה", "אמר", "רבי", "יהודה", "אימתי", "בזמן", "שאין", "מוצא", "ללמוד", "אבל", "מוצא", "ללמוד", "לא", "יטמא"]
def paragraph26 : List String := ["ר'", "יוסי", "אומר", "אף", "בזמן", "שמוצא", "ללמוד", "נמי", "יטמא", "לפי"]

def words : List String := paragraph25 ++ paragraph26
abbrev mayLeave (yehudaView foundPlace : Bool) : Bool := !yehudaView || !foundPlace
abbrev reasons (anyPlace : Bool) : Nat := if anyPlace then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 19).take 1 = ["יוסי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 13).take 5 = ["אבל", "מוצא", "ללמוד", "לא", "יטמא"]) ∧
    (mayLeave true true = false ∧ mayLeave true false = true ∧ mayLeave false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 21).take 6 = ["אף", "בזמן", "שמוצא", "ללמוד", "נמי", "יטמא"]) ∧
    (mayLeave false true = true ∧ (mayLeave y true = true → y = false)) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.PriestLeavingTheLandToStudy
