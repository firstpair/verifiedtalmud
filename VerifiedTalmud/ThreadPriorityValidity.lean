import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 38a:8-9. Rav Yehuda reports Rav’s reconciliation through priority of white before blue.
MODEL: Assume both supplied and numbered by distinct positive positions. Test loss of priority without treating a reversed order as invalidation of the entire act.
-/
namespace Talmud.ThreadPriorityValidity
open Catalog

def test (v w : Person) (a b : Nat) := v=«rav-yehudah-b-yechezkel» ∧ w=«rav» ∧ (0<a ∧ 0<b ∧ a≠b)

theorem criterion (a b : Nat) (h : test «rav-yehudah-b-yechezkel» «rav» a b) :
    ¬(a<b) ↔ b<a ∧ test «rav-yehudah-b-yechezkel» «rav» b a := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> grind

theorem boundary (a b k : Nat) (h : test «rav-yehudah-b-yechezkel» «rav» a b) (p : a<b) :
    test «rav-yehudah-b-yechezkel» «rav» (a+k) b ∧ ¬(a+k<b) ↔ b-a<k := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> grind

end Talmud.ThreadPriorityValidity
