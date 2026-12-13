import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 19b:14. Rav Nahman bar Hisda reports Rabbi Simai’s testimony allowing both full, both short or a mixed pair of Adars.
MODEL: Compare lengths of twenty-nine or thirty days without fixing the order of a mixed pair or the separate default in doubt.
-/
namespace Talmud.FlexibleDoubleAdar
open Catalog

def test (v w : Person) (a b : Nat) := v=«rav-nahman-b-hisda» ∧ w=«rebbi-simai» ∧ ((a=29 ∨ a=30) ∧ (b=29 ∨ b=30))

theorem criterion (a b : Nat) (h : test «rav-nahman-b-hisda» «rebbi-simai» a b) :
    (a+b=59 ↔ a≠b) ∧ (a=b ↔ a+b=58 ∨ a+b=60) := by
  simp [test,«rav-nahman-b-hisda»,«rebbi-simai»] at * <;> grind

theorem boundary (a b c d : Nat) (h : test «rav-nahman-b-hisda» «rebbi-simai» a b) (q : test «rav-nahman-b-hisda» «rebbi-simai» c d) (k : a+b=c+d) :
    a=c ∧ b=d ∨ a=d ∧ b=c := by
  simp [test,«rav-nahman-b-hisda»,«rebbi-simai»] at * <;> grind

end Talmud.FlexibleDoubleAdar
