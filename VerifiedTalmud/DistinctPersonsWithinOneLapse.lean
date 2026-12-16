import VerifiedTalmud.Catalog
/-! 15a:18. For the five wives in the case, count distinct persons by identifier while keeping the kind of prohibition and lapse fixed. The second list is a control for the distinct-person count alone. It does not decide whether some other ground for separate liability applies. -/
namespace Talmud.DistinctPersonsWithinOneLapse
open Catalog

def words : List String := ["אלא", "אימא", "הואיל", "וגופין", "מוחלקין"]

abbrev offerings629 (persons : List Nat) := persons.eraseDups.length

theorem textualCase  :
    ((words.drop 0).take 5 = ["אלא", "אימא", "הואיל", "וגופין", "מוחלקין"]) ∧
    (offerings629 [1,2,3,4,5] = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 5 = ["אלא", "אימא", "הואיל", "וגופין", "מוחלקין"]) ∧
    (offerings629 [1,2,3,4,5] > offerings629 [1,1,1,1,1]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DistinctPersonsWithinOneLapse
