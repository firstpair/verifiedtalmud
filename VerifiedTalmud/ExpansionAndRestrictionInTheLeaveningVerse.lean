import VerifiedTalmud.Catalog
/-! 57a:8–10. The whole offering before removal is distinguished from the additional varieties covered by the next word. For the listed classes and the stated act, the final qualification applies across all three. -/
namespace Talmud.ExpansionAndRestrictionInTheLeaveningVerse
open Catalog

def paragraph8 : List String := ["תנו", "רבנן", "אילו", "נאמר", "(ויקרא", "ב,", "יא)", "אשר", "תקריבו", "לה'", "לא", "תעשה", "חמץ", "הייתי", "אומר", "אין", "לי", "(אלא)", "בלא", "תעשה", "חמץ", "אלא", "קומץ", "בלבד"]
def paragraph9 : List String := ["מנחה", "מנין", "ת\"ל", "מנחה", "שאר", "מנחות", "מנין", "ת\"ל", "(ויקרא", "ב,", "יא)", "כל", "המנחה"]
def paragraph10 : List String := ["אשר", "תקריבו", "לה'", "כשרה", "ולא", "פסולה", "מכאן", "אמרו", "המחמיץ", "את", "הכשירה", "חייב", "ואת", "הפסולה", "פטור"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
inductive Scope60 where | handful | whole | other deriving DecidableEq
open Scope60
abbrev narrow60 (x : Scope60) := x = handful
abbrev middle60 (x : Scope60) := x ≠ other
abbrev final60 (x : Scope60) (fit : Bool) := (middle60 x ∨ x = other) ∧ fit = true

theorem textualCase (x : Scope60) :
    ((words.drop 21).take 3 = ["אלא", "קומץ", "בלבד"] ∧
     (words.drop 24).take 4 = ["מנחה", "מנין", "ת\"ל", "מנחה"]) ∧
    ((middle60 x ∧ ¬ narrow60 x) ↔ x = whole) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x : Scope60) (f : Bool) :
    ((words.drop 35).take 2 = ["כל", "המנחה"] ∧
     (words.drop 45).take 7 = ["המחמיץ", "את", "הכשירה", "חייב", "ואת", "הפסולה", "פטור"]) ∧
    (final60 x f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases f <;> decide

end Talmud.ExpansionAndRestrictionInTheLeaveningVerse
