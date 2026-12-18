import VerifiedTalmud.Catalog
/-! 52a:6–9. Compare three grounds across the examples. Open-ended expenditure, assuming liability in litigation and the described risky field exchanges each supply an objection. Absence of these grounds alone does not authorize an action. The litigation incurs an obligation and the replacement field risks blight. Compare whether either ground alone suffices, independently of the expense flag. -/
namespace Talmud.LimitsOnStewardsSeekingGain
open Catalog

def paragraph6 : List String := ["ועושין", "להן", "לולב", "וערבה", "וסוכה", "וציצית", "וכל", "דבר", "שיש", "לו", "קצבה", "לאיתויי", "שופר", "ולוקחין", "להם", "ספר", "תורה", "תפילין", "ומזוזות", "וכל", "דבר", "שיש", "לו", "קצבה", "לאתויי", "מגילה"]
def paragraph7 : List String := ["ואין", "פוסקין", "עליהם", "צדקה", "ואין", "פודין", "עליהן", "את", "השבויין", "ולא", "כל", "דבר", "שאין", "לו", "קצבה", "לאתויי", "תנחומי", "אבלים"]
def paragraph8 : List String := ["ואין", "אפוטרופין", "רשאין", "לדון", "לחוב", "ולזכות", "בנכסי", "יתומים", "לזכות", "אמאי", "לא", "אלא", "לחוב", "על", "מנת", "לזכות", "בנכסי", "יתומים"]
def paragraph9 : List String := ["ואין", "אפוטרופין", "רשאין", "למכור", "ברחוק", "ולגאול", "בקרוב", "ברעה", "ולגאול", "ביפה", "מ\"ט", "דדלמא", "משתדפין"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev objection1959 (openCost liability exchange : Bool) := openCost || liability || exchange

theorem textualCase (l x : Bool) :
    ((words.drop 6).take 5 = ["וכל", "דבר", "שיש", "לו", "קצבה"] ∧
     (words.drop 35).take 6 = ["ולא", "כל", "דבר", "שאין", "לו", "קצבה"]) ∧
    (objection1959 true l x ≠ objection1959 false l x ↔ l = false ∧ x = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases x <;> decide

theorem consequence (o : Bool) :
    ((words.drop 56).take 6 = ["לחוב", "על", "מנת", "לזכות", "בנכסי", "יתומים"] ∧
     (words.drop 72).take 3 = ["מ\"ט", "דדלמא", "משתדפין"]) ∧
    (objection1959 o true false = true ∧ objection1959 o false true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.LimitsOnStewardsSeekingGain
