import VerifiedTalmud.Catalog
/-! 116b:3–4. The flag says whether they hired a guide. Also by persons. -/
namespace Talmud.CaravanRansom
open Catalog

def paragraph3 : List String := ["ת\"ר", "שיירא", "שהיתה", "מהלכת", "במדבר", "ועמד", "עליה", "גייס", "לטורפה", "מחשבין", "לפי", "ממון", "ואין", "מחשבין", "לפי", "נפשות"]
def paragraph4 : List String := ["ואם", "שכרו", "תייר", "ההולך", "לפניהם", "מחשבין", "אף", "לפי", "נפשות", "ולא", "ישנו", "ממנהג", "החמרין"]

def words : List String := paragraph3 ++ paragraph4
abbrev byPersons3945 (guide : Bool) : Bool := guide

theorem textualCase  :
    ((words.drop 9).take 7 = ["מחשבין", "לפי", "ממון", "ואין", "מחשבין", "לפי", "נפשות"]) ∧
    (byPersons3945 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 9 = ["ואם", "שכרו", "תייר", "ההולך", "לפניהם", "מחשבין", "אף", "לפי", "נפשות"]) ∧
    (byPersons3945 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CaravanRansom
