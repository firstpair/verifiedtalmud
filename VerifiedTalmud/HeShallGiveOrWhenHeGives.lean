import VerifiedTalmud.Catalog
/-! 60a:14–15. The first flag marks Rav Huna’s reading, in which the betrothal takes effect from the start once the money is paid. The second records payment. In his reading the first betrothal begins only at payment, so the other man’s betrothal stands. -/
namespace Talmud.HeShallGiveOrWhenHeGives
open Catalog

def paragraph14 : List String := ["גמ׳", "איתמר", "רב", "הונא", "אמר", "והוא", "יתן", "רב", "יהודה", "אמר", "לכשיתן", "רב", "הונא", "אמר", "והוא", "יתן", "תנאה", "הוי", "מקיים", "תנאה", "ואזיל", "רב", "יהודה", "אמר", "לכשיתן", "לכי", "יהיב", "הוו", "קידושי", "השתא", "מיהא", "לא", "הוו", "קידושי"]
def paragraph15 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "שפשטה", "ידה", "וקבלה", "קידושין", "מאחר", "לרב", "הונא", "לא", "הוו", "קידושי", "לרב", "יהודה", "הוו", "קידושי"]

def words : List String := paragraph14 ++ paragraph15
abbrev laterBetrothalValid (retroactive paid : Bool) := !(retroactive && paid)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 5 = ["רב", "הונא", "אמר", "והוא", "יתן"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 7).take 4 = ["רב", "יהודה", "אמר", "לכשיתן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 11).take 7 = ["רב", "הונא", "אמר", "והוא", "יתן", "תנאה", "הוי"]) ∧
    (laterBetrothalValid true p = false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 43).take 9 = ["לרב", "הונא", "לא", "הוו", "קידושי", "לרב", "יהודה", "הוו", "קידושי"]) ∧
    (laterBetrothalValid false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.HeShallGiveOrWhenHeGives
