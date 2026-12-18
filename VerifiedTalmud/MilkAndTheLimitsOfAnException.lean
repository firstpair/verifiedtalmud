import VerifiedTalmud.Catalog
/-! 6b:9–10. Model the competing accounts as premises in this discussion. The analogy to something taken from a living animal provides a separate ground on either account. The verse blocks extending the novelty to milk from a nonkosher animal. -/
namespace Talmud.MilkAndTheLimitsOfAnException
open Catalog

def paragraph9 : List String := ["הניחא", "למאן", "דאמר", "דם", "נעכר", "ונעשה", "חלב", "אלא", "למאן", "דאמר", "איבריה", "מתפרקין", "הימנה", "ואין", "נפשה", "חוזרת", "עליה", "עד", "עשרים", "וארבעה", "חדש", "מאי", "איכא", "למימר"]
def paragraph10 : List String := ["איצטריך", "סד\"א", "הואיל", "וליכא", "מידי", "דאתי", "מחי", "ושרייה", "רחמנא", "והאי", "חלב", "כי", "אבר", "מן", "החי", "הוא", "ושרי", "והילכך", "אפי'", "בבהמה", "טמאה", "לישתרי", "קמ\"ל"]

def words : List String := paragraph9 ++ paragraph10
abbrev novel1282 (blood livingOrigin : Bool) := blood = true ∨ livingOrigin = true
abbrev allowed1282 (extend kosher : Bool) := kosher = true ∨ extend = true

theorem textualCase (b : Bool) :
    ((words.drop 3).take 4 = ["דם", "נעכר", "ונעשה", "חלב"] ∧
     (words.drop 10).take 3 = ["איבריה", "מתפרקין", "הימנה"] ∧
     (words.drop 33).take 8 = ["והאי", "חלב", "כי", "אבר", "מן", "החי", "הוא", "ושרי"]) ∧
    (novel1282 b true ∧ (novel1282 b false ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (k : Bool) :
    ((words.drop 41).take 6 = ["והילכך", "אפי'", "בבהמה", "טמאה", "לישתרי", "קמ\"ל"]) ∧
    ((allowed1282 true k ∧ ¬ allowed1282 false k) ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.MilkAndTheLimitsOfAnException
