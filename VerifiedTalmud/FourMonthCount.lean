import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 7b:11. Rav Nahman bar Yitzhak counts four months rather than all individual new years.
MODEL: Assign each occurrence once to one of four distinct nonempty months. Multiplicity counts events, without supplying particular calendrical dates.
-/
namespace Talmud.FourMonthCount
open Catalog

def test (v : Person) (a b c d : Nat) := v=«rav-nahman-b-yitzhak» ∧ (0<a ∧ 0<b ∧ 0<c ∧ 0<d)

theorem criterion (a b c d : Nat) (q : test «rav-nahman-b-yitzhak» a b c d) :
    (4<a+b+c+d ↔ 1<a ∨ 1<b ∨ 1<c ∨ 1<d) := by
  simp [test] at * <;> grind

theorem boundary (a b c d : Nat) (q : test «rav-nahman-b-yitzhak» a b c d) (h : a+b+c+d=5) :
    (a=2 ∧ b+c+d=3) ∨ (b=2 ∧ a+c+d=3) ∨ (c=2 ∧ a+b+d=3) ∨ (d=2 ∧ a+b+c=3) := by
  simp [test] at * <;> grind

end Talmud.FourMonthCount
