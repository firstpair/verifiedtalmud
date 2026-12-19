import VerifiedTalmud.Catalog
/-! 31b:6. The flag says whether a gentile’s. Permitted. -/
namespace Talmud.GentileStoreChametz
open Catalog

def words : List String := ["ת\"ר", "חנות", "של", "ישראל", "ומלאי", "של", "ישראל", "ופועלי", "נכרים", "נכנסין", "לשם", "חמץ", "שנמצא", "שם", "אחר", "הפסח", "אסור", "בהנאה", "ואין", "צריך", "לומר", "באכילה", "חנות", "של", "נכרי", "ומלאי", "של", "נכרי", "ופועלי", "ישראל", "נכנסין", "ויוצאין", "לשם", "חמץ", "שנמצא", "שם", "אחר", "הפסח", "מותר", "באכילה", "ואין", "צריך", "לומר", "בהנאה:"]

abbrev permitted4401 (gentileStore : Bool) : Bool := gentileStore

theorem textualCase  :
    ((words.drop 11).take 7 = ["חמץ", "שנמצא", "שם", "אחר", "הפסח", "אסור", "בהנאה"]) ∧
    (permitted4401 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 7 = ["חמץ", "שנמצא", "שם", "אחר", "הפסח", "מותר", "באכילה"]) ∧
    (permitted4401 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileStoreChametz
