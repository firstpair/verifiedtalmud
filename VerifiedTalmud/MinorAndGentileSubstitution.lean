import VerifiedTalmud.Catalog
/-! 2b:7–8. A true flag means the person’s consecration takes effect. A gentile consecrates and never becomes liable. -/
namespace Talmud.MinorAndGentileSubstitution
open Catalog

def paragraph7 : List String := ["מי", "אמרינן", "כיון", "דאמר", "מר", "איש", "מה", "ת\"ל", "(ויקרא", "כז,", "ב)", "כי", "יפליא", "נדר", "לרבות", "מופלא", "הסמוך", "לאיש", "דקדשו", "קדוש", "מדאקדושי", "מקדיש", "אמורי", "נמי", "ממיר", "או", "דלמא", "כיון", "דלאו", "בר", "עונשין", "הוא", "בתמורה", "לא", "מיתפיס"]
def paragraph8 : List String := ["אם", "תימצי", "לומר", "קטן", "עביד", "תמורה", "דהא", "אתי", "לכלל", "עונשין", "עובד", "כוכבים", "מהו", "שימיר", "מי", "אמרת", "מדאקדושי", "מקדיש", "דתניא", "איש", "איש", "מה", "תלמוד", "לומר", "איש", "איש", "לרבות", "את", "העובדי", "כוכבים", "שנודרים", "נדרים", "ונדבות", "כישראל", "אמורי", "נמי", "ממיר", "או", "דלמא", "כיון", "דלא", "אתי", "לכלל", "עונשין", "כי", "עביד", "תמורה", "לא", "קדשה"]

def words : List String := paragraph7 ++ paragraph8
abbrev linkedToConsecration (consecrates : Bool) := consecrates
abbrev linkedToPunishment (willBeLiable : Bool) := willBeLiable

theorem textualCase (c : Bool) :
    ((words.drop 20).take 5 = ["מדאקדושי", "מקדיש", "אמורי", "נמי", "ממיר"]) ∧
    (linkedToConsecration c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 38).take 7 = ["קטן", "עביד", "תמורה", "דהא", "אתי", "לכלל", "עונשין"]) ∧
    (c = true → linkedToConsecration c ≠ linkedToPunishment false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MinorAndGentileSubstitution
