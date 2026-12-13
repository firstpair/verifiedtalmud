import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 94a:11-12. Two answers explain Rav Yehuda opening a previously sold barrel for Ulla.
MODEL: Consider notice to the guest and willingness to open a barrel for this guest even without the sale as alternative sufficient answers to the deception objection. Neither is asserted as historical fact.
-/
namespace Talmud.SoldBarrelDefense
open Catalog

def test (v w : Person) (n r : Prop) := v=«rav-yehudah-b-yechezkel» ∧ w=«ulla» ∧ (n ∨ r)

theorem criterion (n w : Prop) :
    test «rav-yehudah-b-yechezkel» «ulla» n w ∧ ¬test «rav-yehudah-b-yechezkel» «ulla» n False ↔ ¬n ∧ w := by
  simp [test,«rav-yehudah-b-yechezkel»,«ulla»] at * <;> grind

theorem boundary (n w : Prop) :
    test «rav-yehudah-b-yechezkel» «ulla» n False ∧ test «rav-yehudah-b-yechezkel» «ulla» False w ↔ n ∧ w := by
  simp [test,«rav-yehudah-b-yechezkel»,«ulla»] at * <;> grind

end Talmud.SoldBarrelDefense
