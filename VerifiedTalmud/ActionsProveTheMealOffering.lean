import VerifiedTalmud.Catalog
/-! 9b:6–8. The flag says whether its preparation shows its true kind. One slaughter, collection and sprinkling serve all of them, so nothing shows the kind. -/
namespace Talmud.ActionsProveTheMealOffering
open Catalog

def paragraph6 : List String := ["לפי", "שאין", "המנחות", "דומות", "לזבחים", "שהקומץ", "מחבת", "לשם", "מרחשת", "מעשיה", "מוכיחין", "עליה", "שהיא", "מחבת", "חריבה", "לשם", "בלולה", "מעשיה", "מוכיחין", "שהיא", "חריבה"]
def paragraph7 : List String := ["אבל", "בזבחים", "אינו", "כן", "שחיטה", "אחת", "לכולן", "קבלה", "אחת", "לכולן", "זריקה", "אחת", "לכולן"]
def paragraph8 : List String := ["טעמא", "דמעשיה", "מוכיחין", "הא", "אין", "מעשיה", "מוכיחין", "לא", "אמאי", "לימא", "(ויקרא", "ו,", "ז)", "זאת", "תורת", "המנחה", "תורה", "אחת", "לכל", "המנחות"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev fit2389 (actionsProve : Bool) : Bool := actionsProve

theorem textualCase  :
    ((words.drop 5).take 7 = ["שהקומץ", "מחבת", "לשם", "מרחשת", "מעשיה", "מוכיחין", "עליה"]) ∧
    (fit2389 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 9 = ["שחיטה", "אחת", "לכולן", "קבלה", "אחת", "לכולן", "זריקה", "אחת", "לכולן"]) ∧
    (fit2389 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ActionsProveTheMealOffering
