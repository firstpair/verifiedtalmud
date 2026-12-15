import VerifiedTalmud.Catalog
/-! 29a:10. Fix the improper intention under discussion. The time flag marks the offering service as opposed to later consumption. The first flag distinguishes the offering from the officiating priest. This concerns only the specific disqualification in the exposition. -/
namespace Talmud.TimeAndSubjectOfDisqualification
open Catalog

def words : List String := ["אמר", "ליה", "הרי", "הוא", "אומר", "המקריב", "בשעת", "הקרבה", "הוא", "נפסל", "ואינו", "נפסל", "בשלישי", "או", "אינו", "אומר", "המקריב", "אלא", "זה", "כהן", "המקריב", "כשהוא", "אומר", "אותו", "בזבח", "הוא", "מדבר", "ואינו", "מדבר", "בכהן"]

abbrev disqualifiedHere (offering atService : Bool) := offering && atService

theorem textualCase (o : Bool) :
    ((words.drop 6).take 7 = ["בשעת", "הקרבה", "הוא", "נפסל", "ואינו", "נפסל", "בשלישי"]) ∧
    (disqualifiedHere o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o t : Bool) :
    ((words.drop 17).take 4 = ["אלא", "זה", "כהן", "המקריב"] ∧
     (words.drop 23).take 7 = ["אותו", "בזבח", "הוא", "מדבר", "ואינו", "מדבר", "בכהן"]) ∧
    (disqualifiedHere o t = true ↔ o = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases t <;> decide

end Talmud.TimeAndSubjectOfDisqualification
