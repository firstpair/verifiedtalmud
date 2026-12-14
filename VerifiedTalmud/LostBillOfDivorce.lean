import VerifiedTalmud.Catalog
/-! 60b:1–2. The first flag selects Rav Huna’s view, the second records that the bill was torn or lost before the condition was met. Without the second statement one might think Rav Huna concedes for divorce. The model records that he does not. -/
namespace Talmud.LostBillOfDivorce
open Catalog

def paragraph1 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "שנתקרע", "הגט", "או", "שאבד", "לרב", "הונא", "הוי", "גט", "לרב", "יהודה", "לא", "הוי", "גט"]
def paragraph2 : List String := ["וצריכא", "דאי", "אשמעינן", "גבי", "קידושין", "בהא", "קאמר", "רב", "הונא", "משום", "דלקרובה", "קאתי", "אבל", "גירושין", "דלרחקה", "קאתי", "אימא", "מודי", "ליה", "לרב", "יהודה"]

def words : List String := paragraph1 ++ paragraph2
abbrev valid (huna lost : Bool) := huna || !lost

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 8).take 2 = ["לרב", "הונא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 12).take 2 = ["לרב", "יהודה"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 4).take 13 = ["שנתקרע", "הגט", "או", "שאבד", "לרב", "הונא", "הוי", "גט", "לרב", "יהודה", "לא", "הוי", "גט"]) ∧
    (valid true l = true ∧ (valid false l = true ↔ l = false)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 29).take 9 = ["אבל", "גירושין", "דלרחקה", "קאתי", "אימא", "מודי", "ליה", "לרב", "יהודה"]) ∧
    (valid h true = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.LostBillOfDivorce
