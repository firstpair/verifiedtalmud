import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 3:3:2. Rav Yehuda transmits Shmuel’s four-handbreadth trunk explanation. A further qualification requires surrounding public space and lodging below.
MODEL: Assume the case above ten handbreadths. Test these proposed grounds alone without deciding the later basket argument.
-/
namespace Talmud.TreeDomainConditions
open Catalog

def test (v : Person) (reporter : Person) (width : Nat) (surrounded below full : Prop) := v=«shmuel-(amora)» ∧ reporter=«rav-yehudah-b-yechezkel» ∧ 4≤width ∧ (full → surrounded ∧ below)

theorem criterion (w : Nat) (s b : Prop) :
    test «shmuel-(amora)» «rav-yehudah-b-yechezkel» w s b False ∧ ¬test «shmuel-(amora)» «rav-yehudah-b-yechezkel» w s b True ↔ 4≤w ∧ (¬s ∨ ¬b) := by
  simp [test,«shmuel-(amora)»,«rav-yehudah-b-yechezkel»] at * <;> grind

theorem boundary (w k : Nat) (s b : Prop) :
    test «shmuel-(amora)» «rav-yehudah-b-yechezkel» (w+k) s b True ↔ 4-w≤k ∧ s ∧ b := by
  simp [test,«shmuel-(amora)»,«rav-yehudah-b-yechezkel»] at * <;> grind

end Talmud.TreeDomainConditions
