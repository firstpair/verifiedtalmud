import VerifiedTalmud.Catalog
/-! 23a:12. Read this as a linguistic comparison of the anonymous teaching. Each temporal clause repeats its own verb following a temporal introduction. The aligned reading treats the closing purpose clause as an explanation of deliberateness. Locate the single purpose marker after both verbal pairs. -/
namespace Talmud.ParallelClausesInTheAttendantsTeaching
open Catalog

def words : List String := ["תנא", "כשהוא", "מגביה", "מגביה", "בשתי", "ידיו", "וכשהוא", "מכה", "מכה", "בידו", "אחת", "כי", "היכי", "דליתה", "מדידיה:"]

abbrev clauses1677 := [(words.drop 1).take 2,(words.drop 6).take 2]

theorem textualCase  :
    ((words.drop 0).take 1 = ["תנא"] ∧
     (words.drop 11).take 4 = ["כי", "היכי", "דליתה", "מדידיה:"]) ∧
    (clauses1677 = [["כשהוא","מגביה"],["וכשהוא","מכה"]] ∧ words[2]? = words[3]? ∧ words[7]? = words[8]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 4 = ["כי", "היכי", "דליתה", "מדידיה:"]) ∧
    (words.count "כי" = 1 ∧ (words.drop 11).take 2 = ["כי","היכי"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ParallelClausesInTheAttendantsTeaching
