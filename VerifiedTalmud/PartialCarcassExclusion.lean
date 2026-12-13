import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 74a:10. The reading transmitted by Rav Yehuda from Rav, alternatively taught anonymously, identifies a tereifa exception to carcass impurity.
MODEL: For a collection with n candidate animals and e members in the stated exception, count affected cases a assuming no other exclusions. This concerns impurity alone.
-/
namespace Talmud.PartialCarcassExclusion
open Catalog

def test (v w : Person) (n e a : Nat) := v=«rav-yehudah-b-yechezkel» ∧ w=«rav» ∧ (e+a=n)

theorem criterion (n e a : Nat) (h : test «rav-yehudah-b-yechezkel» «rav» n e a) :
    (a<n ↔ 0<e) ∧ (0<a ↔ e<n) := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> omega

theorem boundary (n e a k : Nat) (h : test «rav-yehudah-b-yechezkel» «rav» n e a) :
    test «rav-yehudah-b-yechezkel» «rav» n (e+k) (a-k) ↔ k≤a := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> omega

end Talmud.PartialCarcassExclusion
