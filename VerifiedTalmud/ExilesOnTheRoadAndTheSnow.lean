import VerifiedTalmud.Catalog
/-! 11a:11. The baraita lists roads, bridges, the ovens for the Paschal offerings, and Diaspora Jews who set out and have not arrived; snow and cold are not reasons. Only exiles who have left home and not yet arrived count. The first flag marks having set out, the second having arrived. -/
namespace Talmud.ExilesOnTheRoadAndTheSnow
open Catalog

def words : List String := ["תנו", "רבנן", "אין", "מעברין", "את", "השנה", "אלא", "אם", "כן", "היתה", "צריכה", "מפני", "הדרכים", "ומפני", "הגשרים", "ומפני", "תנורי", "פסחים", "ומפני", "גליות", "ישראל", "שנעקרו", "ממקומן", "ועדיין", "לא", "הגיעו", "אבל", "לא", "מפני", "השלג", "ולא", "מפני", "הצינה", "ולא", "מפני", "גליות", "ישראל", "שלא", "עקרו", "ממקומן"]

abbrev validReasons : List String := ["roads", "bridges", "ovens", "exiles on the way"]
abbrev exilesReason (setOut arrived : Bool) : Bool := setOut && !arrived

theorem textualCase  :
    ((words.drop 2).take 9 = ["אין", "מעברין", "את", "השנה", "אלא", "אם", "כן", "היתה", "צריכה"]) ∧
    (validReasons.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 33).take 7 = ["ולא", "מפני", "גליות", "ישראל", "שלא", "עקרו", "ממקומן"]) ∧
    (exilesReason false a = false ∧ exilesReason true false = true ∧ exilesReason true true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ExilesOnTheRoadAndTheSnow
