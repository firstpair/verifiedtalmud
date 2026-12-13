import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 115b:5-6. Rava claims compatibility with Rav Yehuda by giving the general collateral clause an independent use.
MODEL: Test whether an additional prohibition is needed on the proposed redundancy argument, distinguishing another object from repetition.
-/
namespace Talmud.GeneralClauseAllocation
open Catalog

def test (v w : Person) (n r : Prop) := v=«rava» ∧ w=«rav-yehudah-b-yechezkel» ∧ (n ∧ ¬r)

theorem criterion (n r : Prop) :
    test «rava» «rav-yehudah-b-yechezkel» n False ∧ ¬test «rava» «rav-yehudah-b-yechezkel» n r ↔ n ∧ r := by
  simp [test,«rava»,«rav-yehudah-b-yechezkel»] at * <;> grind

theorem boundary (n r a b : Prop) (q : test «rava» «rav-yehudah-b-yechezkel» n r) (k : a) :
    ¬test «rava» «rav-yehudah-b-yechezkel» a b ↔ b ∧ ¬r := by
  simp [test,«rava»,«rav-yehudah-b-yechezkel»] at * <;> grind

end Talmud.GeneralClauseAllocation
