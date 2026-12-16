import VerifiedTalmud.Catalog
/-! 34a:6. The teaching explicitly describes a change toward acquittal. Treat a reported possibility as requiring that the change be possible. The reply attributes silence to a focus on acquittal. The wording alone therefore accommodates either view of the reverse change. -/
namespace Talmud.WhichReversalTheTannaPursues
open Catalog

def words : List String := ["ת\"ש", "דנין", "אלו", "כנגד", "אלו", "עד", "שיראה", "אחד", "מן", "המחייבין", "דברי", "המזכין", "ואם", "איתא", "ליתני", "נמי", "איפכא", "תנא", "אזכות", "קא", "מהדר", "אחובה", "לא", "קא", "מהדר"]

abbrev mentions109 (toAcquit : Bool) := toAcquit
abbrev consistent109 (toAcquit possible : Bool) := !mentions109 toAcquit || possible

theorem textualCase (p : Bool) :
    ((words.drop 5).take 7 = ["עד", "שיראה", "אחד", "מן", "המחייבין", "דברי", "המזכין"] ∧
     (words.drop 17).take 8 = ["תנא", "אזכות", "קא", "מהדר", "אחובה", "לא", "קא", "מהדר"]) ∧
    (consistent109 true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 14).take 3 = ["ליתני", "נמי", "איפכא"] ∧
     (words.drop 17).take 8 = ["תנא", "אזכות", "קא", "מהדר", "אחובה", "לא", "קא", "מהדר"]) ∧
    (consistent109 false p = true ∧ consistent109 false (!p) = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WhichReversalTheTannaPursues
