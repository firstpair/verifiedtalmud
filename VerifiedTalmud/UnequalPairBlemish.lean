import VerifiedTalmud.Catalog
/-! 44a:10–11. Each flag classifies one member of a pair into one of two kinds. The cited teaching applies the term to any pair whose members are unlike, as with one black and one white. -/
namespace Talmud.UnequalPairBlemish
open Catalog

def paragraph10 : List String := ["סכי", "שמש:", "תני", "רב", "יוסף", "סני", "שמש", "זגדיין", "מחוי", "רב", "הונא", "חד", "מדידן", "וחד", "מדידהו", "ואיקפד", "רב", "יהודה"]
def paragraph11 : List String := ["מיתיבי", "שכבנא", "שגביניו", "שוכבים", "זגדום", "אחד", "שחור", "ואחד", "לבן", "תנא", "כל", "זוגא", "דלא", "שוי", "להדדי", "זגדום", "קרי", "ליה"]

def words : List String := paragraph10 ++ paragraph11
abbrev mismatched (a b : Bool) := a != b

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 4).take 1 = ["יוסף"]) else
  if p = «rav-huna» then decide ((words.drop 10).take 1 = ["הונא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 17).take 1 = ["יהודה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 11).take 4 = ["חד", "מדידן", "וחד", "מדידהו"]) ∧
    (mismatched a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 23).take 4 = ["אחד", "שחור", "ואחד", "לבן"] ∧
     (words.drop 28).take 5 = ["כל", "זוגא", "דלא", "שוי", "להדדי"]) ∧
    (mismatched a b = mismatched b a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.UnequalPairBlemish
