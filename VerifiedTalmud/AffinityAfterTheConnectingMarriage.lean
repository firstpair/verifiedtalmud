import VerifiedTalmud.Catalog
/-! 53a:16–17. Fix a tie established by either betrothal or completed marriage. Assume no other marriage after death. Assume the established marriage continues until the son’s death. Distinguish the two grounds for liability. -/
namespace Talmud.AffinityAfterTheConnectingMarriage
open Catalog

def paragraph16 : List String := ["הבא", "על", "אשת", "אב", "חייב", "משום", "אשת", "אב", "ומשום", "אשת", "איש", "בין", "בחיי", "אביו", "בין", "לאחר", "מיתת", "אביו", "בין", "מן", "האירוסין", "בין", "מן", "הנישואין"]
def paragraph17 : List String := ["הבא", "על", "כלתו", "חייב", "עליה", "משום", "כלתו", "ומשום", "אשת", "איש", "בין", "בחיי", "בנו", "בין", "לאחר", "מיתת", "בנו", "בין", "מן", "האירוסין", "בין", "מן", "הנישואין:"]

def words : List String := paragraph16 ++ paragraph17
abbrev affinity (betrothed married : Bool) := betrothed || married
abbrev grounds (tie currentMarriage : Bool) := (tie, currentMarriage)

theorem textualCase (b : Bool) :
    ((words.drop 4).take 7 = ["חייב", "משום", "אשת", "אב", "ומשום", "אשת", "איש"] ∧
     (words.drop 18).take 6 = ["בין", "מן", "האירוסין", "בין", "מן", "הנישואין"]) ∧
    (grounds (affinity b (!b)) false = (true,false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (living : Bool) :
    ((words.drop 27).take 7 = ["חייב", "עליה", "משום", "כלתו", "ומשום", "אשת", "איש"] ∧
     (words.drop 34).take 7 = ["בין", "בחיי", "בנו", "בין", "לאחר", "מיתת", "בנו"]) ∧
    (grounds (affinity false true) living = (true,true) ↔ living = true) := by
  refine ⟨by decide, ?_⟩
  cases living <;> decide

end Talmud.AffinityAfterTheConnectingMarriage
