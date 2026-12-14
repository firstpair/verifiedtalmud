import VerifiedTalmud.Catalog
/-! 13b:15–16. The flags mark two animals and one kind of sanctity. That is the case first asked (see 9b); the paragraph names no one, so no person is linked. The flags mark that the first case is resolved against substitution and that the second case has two sanctities in one animal. The second question follows only on that resolution. -/
namespace Talmud.SubstitutionAcrossBodiesAndSanctities
open Catalog

def paragraph15 : List String := ["בשני", "גופין", "וקדושה", "אחת", "מאי"]
def paragraph16 : List String := ["ואם", "תימצא", "לומר", "קדושה", "אחת", "(או", "לא)", "אלא", "שתי", "קדושות", "וגוף", "אחד", "מאי", "תיבעי"]

def words : List String := paragraph15 ++ paragraph16
abbrev firstCase (twoBodies oneSanctity : Bool) : Bool := twoBodies && oneSanctity
abbrev secondAsked (firstAnswerNo twoSanctitiesOneBody : Bool) : Bool := firstAnswerNo && twoSanctitiesOneBody

theorem textualCase (b s : Bool) :
    ((words.drop 0).take 5 = ["בשני", "גופין", "וקדושה", "אחת", "מאי"]) ∧
    (firstCase b s = true ↔ b = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem consequence (n t : Bool) :
    ((words.drop 12).take 6 = ["אלא", "שתי", "קדושות", "וגוף", "אחד", "מאי"]) ∧
    (secondAsked n t = true ↔ n = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases t <;> decide

end Talmud.SubstitutionAcrossBodiesAndSanctities
