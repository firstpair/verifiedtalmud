import VerifiedTalmud.Catalog
/-! 151a:5. For bride. The flag says whether made for a Jew. -/
namespace Talmud.WaitAtBoundaryForBride
open Catalog

def words : List String := ["מתני׳", "מחשיכין", "על", "התחום", "לפקח", "על", "עסקי", "כלה", "ועל", "עסקי", "המת", "להביא", "לו", "ארון", "ותכריכים", "נכרי", "שהביא", "חלילין", "בשבת", "לא", "יספוד", "בהן", "ישראל", "אא\"כ", "באו", "ממקום", "קרוב", "עשו", "לו", "ארון", "וחפרו", "לו", "קבר", "יקבר", "בו", "ישראל", "ואם", "בשביל", "ישראל", "לא", "יקבר", "בו", "עולמית:"]

abbrev buried5115 (forJew : Bool) : Bool := !forJew

theorem textualCase  :
    ((words.drop 1).take 7 = ["מחשיכין", "על", "התחום", "לפקח", "על", "עסקי", "כלה"]) ∧
    (buried5115 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 36).take 7 = ["ואם", "בשביל", "ישראל", "לא", "יקבר", "בו", "עולמית:"]) ∧
    (buried5115 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WaitAtBoundaryForBride
