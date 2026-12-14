import VerifiedTalmud.Catalog
/-! 160b:11. The first flag marks a bill of divorce, the second the rule that documents are not treated differently. So that bills of divorce and other documents are not distinguished; without that rule other documents would not need it. -/
namespace Talmud.DocumentsLikeBillsOfDivorce
open Catalog

def words : List String := ["התינח", "גיטין", "שטרות", "מאי", "איכא", "למימר", "כדי", "שלא", "תחלק", "בין", "גיטין", "לשטרות"]

abbrev tiedProcedure (divorceBill sameRuleForAll : Bool) := divorceBill || sameRuleForAll

theorem textualCase (s : Bool) :
    ((words.drop 0).take 6 = ["התינח", "גיטין", "שטרות", "מאי", "איכא", "למימר"]) ∧
    (tiedProcedure true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 6).take 6 = ["כדי", "שלא", "תחלק", "בין", "גיטין", "לשטרות"]) ∧
    (tiedProcedure false true = true ∧ tiedProcedure false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DocumentsLikeBillsOfDivorce
