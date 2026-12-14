import VerifiedTalmud.Catalog
/-! 13b:6–8. An intoxicating amount: a quarter-log of wine forty days old. The model counts quarter-logs and the wine’s age in days. To warn against any amount, even wine fresh from the vat, though such drinking does not reach the intoxicating measure. -/
namespace Talmud.QuarterLogOfFortyDayWine
open Catalog

def paragraph6 : List String := ["ר\"א", "אומר", "כו':", "ת\"ר", "(ויקרא", "י,", "ט)", "יין", "ושכר", "אל", "תשת", "יכול", "אפילו", "כל", "שהוא", "אפילו", "מגתו"]
def paragraph7 : List String := ["ת\"ל", "ושכר", "אין", "אסור", "אלא", "כדי", "לשכר", "וכמה", "כדי", "לשכר", "רביעית", "יין", "בן", "מ'", "יום"]
def paragraph8 : List String := ["אם", "כן", "מה", "ת\"ל", "יין", "לומר", "לך", "שמוזהרין", "עליו", "כל", "שהוא", "ומוזהרין", "עליו", "מגתו"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev capital (quarterLogs ageDays : Nat) : Bool := decide (quarterLogs ≥ 1) && decide (ageDays ≥ 40)

theorem textualCase  :
    ((words.drop 19).take 11 = ["אין", "אסור", "אלא", "כדי", "לשכר", "וכמה", "כדי", "לשכר", "רביעית", "יין", "בן"]) ∧
    (capital 1 40 = true ∧ capital 1 39 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 37).take 9 = ["לומר", "לך", "שמוזהרין", "עליו", "כל", "שהוא", "ומוזהרין", "עליו", "מגתו"]) ∧
    (capital 0 0 = false ∧ capital 2 40 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.QuarterLogOfFortyDayWine
