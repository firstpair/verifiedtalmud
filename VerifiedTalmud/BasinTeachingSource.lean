import VerifiedTalmud.Catalog
/-! 58b:16. Rav Sherevya, who gives the answer, has no catalog entry and is not modeled. Record only the tanna he names. The witness shows the baraita introduced in Rabbi Yose the Galilean’s name. No other person is marked by this record. -/
namespace Talmud.BasinTeachingSource
open Catalog

def words : List String := ["ורב", "שרביא", "אמר", "הא", "מני", "רבי", "יוסי", "הגלילי", "היא", "דתניא", "רבי", "יוסי", "הגלילי", "אומר", "מתוך", "שנאמר", "(שמות", "מ,", "ז)", "ונתת", "את", "הכיור", "בין", "אהל", "מועד", "וגומר", "(שמות", "מ,", "ו)", "ואת"]

abbrev named (p : Person) : Bool := decide (p = «rabbi-yose-hagelili»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 6).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 3).take 6 = ["הא", "מני", "רבי", "יוסי", "הגלילי", "היא"]) ∧
    (named «rabbi-yose-hagelili» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 9).take 5 = ["דתניא", "רבי", "יוסי", "הגלילי", "אומר"]) ∧
    (named «rabbi-yose-hagelili» = true ∧ ∀ p : Person, named p = true → p = «rabbi-yose-hagelili») := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, fun p h => of_decide_eq_true h⟩

end Talmud.BasinTeachingSource
