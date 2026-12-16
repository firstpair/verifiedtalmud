import VerifiedTalmud.Catalog
/-! 77a:1. The family flag distinguishes annulment by father or husband from dissolution by an authority. Both readings limit the latter to Shabbat needs. The dilemma concerns whether the purpose qualification also governs family annulment. Neither answer is assumed. -/
namespace Talmud.TheScopeOfShabbatNeed
open Catalog

def words : List String := ["תנן", "התם", "מפירין", "נדרים", "בשבת", "ונשאלין", "לנדרים", "שהן", "לצורך", "השבת", "איבעיא", "להו", "מפירין", "נדרים", "בשבת", "לצורך", "השבת", "או", "דלמא", "אפי'", "שלא", "לצורך"]

abbrev permission755 (wide family need : Bool) := need || (wide && family)

theorem textualCase (w n : Bool) :
    ((words.drop 5).take 5 = ["ונשאלין", "לנדרים", "שהן", "לצורך", "השבת"]) ∧
    (permission755 w false n = n) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases n <;> decide

theorem consequence (f n : Bool) :
    ((words.drop 12).take 10 = ["מפירין", "נדרים", "בשבת", "לצורך", "השבת", "או", "דלמא", "אפי'", "שלא", "לצורך"]) ∧
    (permission755 true f n ≠ permission755 false f n ↔ f = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases n <;> decide

end Talmud.TheScopeOfShabbatNeed
