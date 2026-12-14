import VerifiedTalmud.Catalog
/-! 32b:8–9. Count the Ten Commandments as one passage and add the three passages of Shema. Add the blessing for the outgoing watch to the three weekday blessings. -/
namespace Talmud.MorningReadingsAndBlessings
open Catalog

def paragraph8 : List String := ["א", "אמר", "להם", "הממונה", "ברכו", "ברכה", "אחת", "והם", "ברכו", "קראו", "עשרת", "הדברות", "שמע", "והיה", "אם", "שמוע", "ויאמר"]
def paragraph9 : List String := ["ברכו", "את", "העם", "שלש", "ברכות", "אמת", "ויציב", "ועבודה", "וברכת", "כהנים", "ובשבת", "מוסיפין", "ברכה", "אחת", "למשמר", "היוצא:"]

def words : List String := paragraph8 ++ paragraph9


theorem textualCase (c s : Nat) :
    ((words.drop 9).take 8 = ["קראו", "עשרת", "הדברות", "שמע", "והיה", "אם", "שמוע", "ויאמר"]) ∧
    (c = 1 → s = 3 → c + s = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (w s : Nat) :
    ((words.drop 17).take 5 = ["ברכו", "את", "העם", "שלש", "ברכות"] ∧
     (words.drop 27).take 4 = ["ובשבת", "מוסיפין", "ברכה", "אחת"]) ∧
    (w = 3 → s = w + 1 → s = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MorningReadingsAndBlessings
