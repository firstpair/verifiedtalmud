import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 24b:5-9. Rava asks about an analogy for large stock. Rav Naḥman bar Yitzḥak proposes a text whose scope is disputed. A universal two-month premise is rejected for small stock.
MODEL: Model logical readings only. An answer directed at small stock excludes a universal analogy but does not settle extension to large stock. No medical claim.
-/
namespace Talmud.TwoMonthAnalogy
open Catalog

def test (v : Person) (large small uniform : Prop) := v=«rava» ∧ (uniform → large ∧ small) ∨ v=«rav-nahman-b-yitzhak» ∧ ¬small

theorem criterion (l s u : Prop) :
    test «rava» l s u ∧ test «rav-nahman-b-yitzhak» l s u ↔ ¬s ∧ ¬u := by
  simp [test,«rava»,«rav-nahman-b-yitzhak»] at * <;> grind

theorem boundary (s u : Prop) :
    (∀ l : Prop, test «rava» l s u ∧ test «rav-nahman-b-yitzhak» l s u) ↔ ¬s ∧ ¬u := by
  constructor
  · intro h
    exact (criterion True s u).mp (h True)
  · intro h l
    exact (criterion l s u).mpr h

end Talmud.TwoMonthAnalogy
