import VerifiedTalmud.Catalog
/-! 6b:13–14. On the view that the halakha comes to reduce, the third wall is reduced to a handbreadth; on the other it adds to a full wall. One unit stands for a handbreadth. Both hold the tradition of four written mentions of sukka; one Sage expounds the first mention and one does not, so one counts four and the other three. -/
namespace Talmud.HalakhaReducesOrAddsAWall
open Catalog

def paragraph13 : List String := ["ואיבעית", "אימא", "דכולי", "עלמא", "יש", "אם", "למסורת", "והכא", "בהא", "קמיפלגי", "מ\"ס", "כי", "אתאי", "הלכתא", "לגרע", "ומ\"ס", "כי", "אתאי", "הלכתא", "להוסיף"]
def paragraph14 : List String := ["ואיבעית", "אימא", "דכולי", "עלמא", "כי", "אתאי", "הלכתא", "לגרע", "ויש", "אם", "למסורת", "והכא", "בדורשין", "תחילות", "קמיפלגי", "מ\"ס", "דורשין", "תחילות", "ומ\"ס", "אין", "דורשין", "תחילות"]

def words : List String := paragraph13 ++ paragraph14
abbrev thirdWall (halakhaReduces : Bool) (full : Nat) : Nat := if halakhaReduces then 1 else full
abbrev mentionsUsed (expoundsFirst : Bool) (mentions : Nat) : Nat := if expoundsFirst then mentions else mentions - 1

theorem textualCase  :
    ((words.drop 11).take 4 = ["כי", "אתאי", "הלכתא", "לגרע"]) ∧
    (thirdWall true 3 = 1 ∧ thirdWall false 3 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 3 = ["בדורשין", "תחילות", "קמיפלגי"]) ∧
    (mentionsUsed true 4 = 4 ∧ mentionsUsed false 4 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalakhaReducesOrAddsAWall
