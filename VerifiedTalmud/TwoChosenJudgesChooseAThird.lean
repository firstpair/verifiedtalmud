import VerifiedTalmud.Catalog
/-! 23a:13. Each litigant chooses one judge, and the two chosen choose one more, so the court has three. The first flag marks the statement Rav Yehuda reports, the second that he reports it in the name of Rav. The Gemara suggests the dispute turns on that statement. -/
namespace Talmud.TwoChosenJudgesChooseAThird
open Catalog

def words : List String := ["וחכמים", "אומרים", "כו':", "נימא", "בדרב", "יהודה", "אמר", "רב", "קמיפלגי"]

abbrev bench (chosenByLitigants : Nat) : Nat := chosenByLitigants + 1
abbrev followsRav (reported rav : Bool) : Bool := reported && rav

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 7).take 1 = ["רב"]) else
  false

theorem textualCase (c : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 2 = ["וחכמים", "אומרים"]) ∧
    (c = 2 → bench c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold bench
  omega

theorem consequence (y r : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 3).take 6 = ["נימא", "בדרב", "יהודה", "אמר", "רב", "קמיפלגי"]) ∧
    (followsRav y r = true ↔ y = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases r <;> decide

end Talmud.TwoChosenJudgesChooseAThird
