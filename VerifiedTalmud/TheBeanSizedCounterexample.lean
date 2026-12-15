import VerifiedTalmud.Catalog
/-! 40b:17. Following the aligned question about size disparity, take a bean as one unit. Test a larger member twice that size. Assume the reported fitness in the bean case with the larger member twice as large and no unrelated defect. -/
namespace Talmud.TheBeanSizedCounterexample
open Catalog

def words : List String := ["אזנו", "אחת", "גדולה", "וכו':", "ורבנן", "עד", "כמה", "תניא", "אחרים", "אומרים", "אפילו", "אינה", "לשניה", "אלא", "כפול", "כשירה:"]

abbrev doubleSize (large small : Nat) := large = 2 * small
abbrev beanCase (large small : Nat) := small = 1 ∧ small < large

theorem textualCase  :
    ((words.drop 4).take 3 = ["ורבנן", "עד", "כמה"]) ∧
    (doubleSize 2 1 ∧ beanCase 2 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (fit : Nat → Nat → Prop) (accepted : fit 2 1) :
    ((words.drop 10).take 6 = ["אפילו", "אינה", "לשניה", "אלא", "כפול", "כשירה:"]) ∧
    (¬ (∀ l s, doubleSize l s → ¬ fit l s)) := by
  refine ⟨by decide, ?_⟩
  exact fun rule => rule 2 1 (by decide) accepted

end Talmud.TheBeanSizedCounterexample
