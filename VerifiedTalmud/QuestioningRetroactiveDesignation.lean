import VerifiedTalmud.Catalog
/-! 14a:6. The preceding explanation uses a later event to clarify an earlier designation. Test compatibility conditionally on the attributed rejection. Identify the source question and the bare introduction to the proposed baraita. Its evidentiary force remains open here. -/
namespace Talmud.QuestioningRetroactiveDesignation
open Catalog

def words : List String := ["והא", "לית", "ליה", "לרבי", "יהודה", "ברירה", "מנא", "לן", "אי", "נימא", "מדתניא"]

abbrev consistent (rejects requiresRetroactive : Bool) := !(rejects && requiresRetroactive)
abbrev challenge := words.drop 6

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["לרבי", "יהודה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["והא", "לית", "ליה", "לרבי", "יהודה", "ברירה"]) ∧
    (consistent true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 5 = ["מנא", "לן", "אי", "נימא", "מדתניא"]) ∧
    (challenge = ["מנא","לן","אי","נימא","מדתניא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.QuestioningRetroactiveDesignation
