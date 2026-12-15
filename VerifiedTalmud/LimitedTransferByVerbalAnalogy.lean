import VerifiedTalmud.Catalog
/-! 78b:9. Represent the principal provision and a secondary condition separately. The first coordinate follows the source under this view. Compare the limited transfer with a complete copy, leaving the specific legal conditions abstract. -/
namespace Talmud.LimitedTransferByVerbalAnalogy
open Catalog

def words : List String := ["הא", "כמאן", "דאמר", "דון", "מינה", "ואוקי", "באתרא"]

abbrev transferred (mainSource localDetail : Bool) := (mainSource,localDetail)

theorem textualCase (s d : Bool) :
    ((words.drop 0).take 5 = ["הא", "כמאן", "דאמר", "דון", "מינה"]) ∧
    ((transferred s d).1 = s ∧ (transferred s d).1 = (transferred s (!d)).1) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence (m l s : Bool) :
    ((words.drop 5).take 2 = ["ואוקי", "באתרא"]) ∧
    (transferred m l ≠ (m,s) ↔ l ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases l <;> cases s <;> decide

end Talmud.LimitedTransferByVerbalAnalogy
