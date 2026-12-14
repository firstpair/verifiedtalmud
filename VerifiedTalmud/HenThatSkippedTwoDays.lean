import VerifiedTalmud.Catalog
/-! 39b:6. The hen laid on days 1 and 3, skipped two days and laid on day 6. Perforce it continues from the lay ahead of it, so the next lay is on day 8. From the outset the hen laid on odd days, so the original pattern would have given day 7; the rejected reading differs from the one adopted. -/
namespace Talmud.HenThatSkippedTwoDays
open Catalog

def words : List String := ["כי", "הדרה", "נקטה", "כדלקמיה", "נקטה", "או", "כדמעיקרא", "נקטה", "על", "כרחך", "כדלקמיה", "נקטה"]

abbrev nextLay (lastLay : Nat) : Nat := lastLay + 2
abbrev originalLays (d : Nat) : Bool := d % 2 == 1

theorem textualCase  :
    ((words.drop 8).take 4 = ["על", "כרחך", "כדלקמיה", "נקטה"]) ∧
    (nextLay 6 = 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["או", "כדמעיקרא", "נקטה"]) ∧
    (originalLays 7 = true ∧ nextLay 6 ≠ 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HenThatSkippedTwoDays
