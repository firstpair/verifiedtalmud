import VerifiedTalmud.Catalog
/-! 19b:1. Rav Yehuda responds to Levi bar Shmuel from 19a. The preceding discussion distinguishes a Megilla visibly shorter or longer than its neighbors. Hold other reading conditions fixed and test only the failure of a combined scroll to distinguish the Megilla. -/
namespace Talmud.ReadingAmongTheOtherWritings
open Catalog

def words : List String := ["הכתובה", "בין", "הכתובים", "אמר", "ליה", "הרי", "אמרו", "הקורא", "במגילה", "הכתובה", "בין", "הכתובים", "לא", "יצא"]

abbrev objection697 (combined distinct : Bool) := combined && !distinct

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 2 = ["אמר", "ליה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 3 = ["הכתובה", "בין", "הכתובים"]) ∧
    (objection697 c false = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 7).take 7 = ["הקורא", "במגילה", "הכתובה", "בין", "הכתובים", "לא", "יצא"]) ∧
    (objection697 c d = true ↔ c = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

end Talmud.ReadingAmongTheOtherWritings
