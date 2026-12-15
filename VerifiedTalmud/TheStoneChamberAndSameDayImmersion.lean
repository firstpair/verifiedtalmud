import VerifiedTalmud.Catalog
/-! 2a:3–4. Count the seven preparatory days in the Stone Chamber, excluding the burning day. Hold all other conditions fixed. The Sadducees require sunset and the reported practice accepts same-day immersion. -/
namespace Talmud.TheStoneChamberAndSameDayImmersion
open Catalog

def paragraph3 : List String := ["גמ׳", "תנן", "התם", "שבעת", "ימים", "קודם", "שריפת", "הפרה", "היו", "מפרישין", "כהן", "השורף", "את", "הפרה", "מביתו", "ללשכה", "שעל", "פני", "הבירה", "צפונה", "מזרחה", "ולשכת", "בית", "האבן", "היתה", "נקראת", "ולמה", "נקרא", "שמה", "לשכת", "בית", "האבן", "שכל", "מעשיה", "בכלי", "גללים", "בכלי", "אבנים", "ובכלי", "אדמה"]
def paragraph4 : List String := ["מאי", "טעמא", "כיון", "דטבול", "יום", "כשר", "בפרה", "דתנן", "מטמאין", "היו", "הכהן", "השורף", "את", "הפרה", "ומטבילין", "אותו", "להוציא", "מלבן", "של", "צדוקין", "שהיו", "אומרים", "במעורבי", "השמש", "היתה", "נעשית"]

def words : List String := paragraph3 ++ paragraph4
abbrev separationDays : Nat := 7
abbrev fit (immersed sunset strict : Bool) := immersed && (sunset || !strict)

theorem textualCase  :
    ((words.drop 3).take 5 = ["שבעת", "ימים", "קודם", "שריפת", "הפרה"] ∧
     (words.drop 21).take 5 = ["ולשכת", "בית", "האבן", "היתה", "נקראת"]) ∧
    (2 * separationDays = 14) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 42).take 5 = ["כיון", "דטבול", "יום", "כשר", "בפרה"] ∧
     (words.drop 62).take 4 = ["במעורבי", "השמש", "היתה", "נעשית"]) ∧
    ((fit true s false ≠ fit true s true) ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheStoneChamberAndSameDayImmersion
