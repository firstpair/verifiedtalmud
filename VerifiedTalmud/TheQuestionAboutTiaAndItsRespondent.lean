import VerifiedTalmud.Catalog
/-! 58b:17. The two-word question requests a gloss of tia. The definition begins on 59a. Only the reporting verb and name follow the question. The plant identification belongs to the next paragraph. -/
namespace Talmud.TheQuestionAboutTiaAndItsRespondent
open Catalog

def words : List String := ["מאי", "תיעה", "אמר", "רב", "יהודה"]

abbrev respondent := «rav-yehudah-b-yechezkel»
abbrev question := words.take 2
abbrev introduction := words.drop 2

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 5 = ["מאי", "תיעה", "אמר", "רב", "יהודה"]) ∧
    (respondent = «rav-yehudah-b-yechezkel» ∧ question = ["מאי","תיעה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 1).take 4 = ["תיעה", "אמר", "רב", "יהודה"]) ∧
    (introduction = ["אמר","רב","יהודה"] ∧ introduction.drop 3 = []) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheQuestionAboutTiaAndItsRespondent
