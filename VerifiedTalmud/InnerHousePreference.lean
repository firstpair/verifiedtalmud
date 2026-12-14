import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 65a:8-10. The passage distinguishes matched transfers from an inner gift with an outer sale.
MODEL: Each flag denotes a gift as opposed to a sale in the two simultaneous transfers. The test records a right of access through the outer property.
-/
namespace Talmud.InnerHousePreference
open Catalog

def test (i o : Prop) := i ∧ ¬o

theorem criterion (i o : Prop) :
    (test i o ∨ test o i) ↔ ¬(i ↔ o) := by
  simp [test] at * <;> grind

theorem boundary (i o : Prop) (h : test i o) :
    ¬test o i ∧ ¬test i i ∧ ¬test o o := by
  simp [test] at * <;> grind

end Talmud.InnerHousePreference
