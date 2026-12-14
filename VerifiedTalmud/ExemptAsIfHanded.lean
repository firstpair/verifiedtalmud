import VerifiedTalmud.Catalog
/-! 33a:15–16. A true flag means he declared the liable party exempt. The first flag marks a monetary case and the second a correction toward liability. -/
namespace Talmud.ExemptAsIfHanded
open Catalog

def paragraph15 : List String := ["בשלמא", "חייב", "את", "הזכאי", "כגון", "שנטל", "ונתן", "ביד", "אלא", "זיכה", "את", "החייב", "היכי", "משכחת", "לה", "דאמר", "ליה", "פטור", "אתה", "והא", "לא", "נטל", "ונתן", "ביד", "כיון", "דאמר", "פטור", "אתה", "כמו", "שנטל", "ונתן", "ביד", "דמי"]
def paragraph16 : List String := ["אלא", "מתניתין", "דקתני", "דיני", "ממונות", "מחזירין", "בין", "לזכות", "בין", "לחובה", "בשלמא", "לזכות", "משכחת", "לה", "דא\"ל", "מעיקרא", "חייב", "אתה", "ולא", "נטל", "ולא", "נתן", "ביד", "אלא", "לחובה", "היכי", "משכחת", "לה", "דאמר", "ליה", "פטור", "אתה", "והאמרת", "כיון", "דא\"ל", "פטור", "אתה", "כמו", "שנטל", "ונתן", "ביד", "דמי"]

def words : List String := paragraph15 ++ paragraph16
abbrev handed (declared : Bool) := declared
abbrev reversed (monetary _toLiability : Bool) := monetary

theorem textualCase (d : Bool) :
    ((words.drop 24).take 9 = ["כיון", "דאמר", "פטור", "אתה", "כמו", "שנטל", "ונתן", "ביד", "דמי"]) ∧
    (handed d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (l : Bool) :
    ((words.drop 36).take 7 = ["דיני", "ממונות", "מחזירין", "בין", "לזכות", "בין", "לחובה"]) ∧
    (reversed true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ExemptAsIfHanded
