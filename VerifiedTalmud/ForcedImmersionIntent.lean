import VerifiedTalmud.Catalog
/-! 31b:20–21. Real intent. Eat teruma. -/
namespace Talmud.ForcedImmersionIntent
open Catalog

def paragraph20 : List String := ["היכי", "דמי", "נדה", "שנאנסה", "וטבלה", "אילימא", "דאנסה", "חבירתה", "ואטבלה", "כוונה", "דחברתה", "כוונה", "מעלייתא", "היא"]
def paragraph21 : List String := ["ועוד", "בתרומה", "נמי", "אכלה", "דתנן", "החרשת", "והשוטה", "והסומא", "ושנטרפה", "דעתה", "אם", "יש", "להן", "פקחות", "מתקנות", "אותן", "אוכלות", "בתרומה"]

def words : List String := paragraph20 ++ paragraph21
abbrev intent5098 : Bool := true

theorem textualCase  :
    ((words.drop 9).take 5 = ["כוונה", "דחברתה", "כוונה", "מעלייתא", "היא"]) ∧
    (intent5098 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 8 = ["אם", "יש", "להן", "פקחות", "מתקנות", "אותן", "אוכלות", "בתרומה"]) ∧
    (intent5098 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForcedImmersionIntent
