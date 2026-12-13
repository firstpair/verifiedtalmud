import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 1:3:10. Rabbi Ḥiyya the Elder directs Rav to eat ordinary food in purity all year if able, otherwise for seven days.
MODEL: Model meeting at least the prescribed number of days, without assuming consecutiveness or transfer from one year to another.
-/
namespace Talmud.AnnualPurityTarget
open Catalog

def test (v : Person) (able : Prop) (year days : Nat) := v=«rabbi-chiyya» ∧ ((able ∧ year≤days) ∨ (¬able ∧ 7≤days))

theorem criterion (y d : Nat) :
    test «rabbi-chiyya» False y d ∧ ¬test «rabbi-chiyya» True y d ↔ 7≤d ∧ d<y := by
  simp [test] at * <;> grind

theorem boundary (y d k : Nat) :
    test «rabbi-chiyya» True y (d+k) ↔ y-d≤k := by
  simp [test] at * <;> grind

end Talmud.AnnualPurityTarget
