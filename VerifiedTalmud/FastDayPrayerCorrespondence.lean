import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 4:3:9. Rabbi Helbo relates the fast’s twenty-four blessings to three prayer expressions in Solomon’s passage.
MODEL: Assume separate counts summing to twenty-four without asserting their individual frequencies.
-/
namespace Talmud.FastDayPrayerCorrespondence
open Catalog

def test (v w : Person) (x y z : Nat) := v=«rabbi-helbo» ∧ w=«king-solomon» ∧ x+y+z=24

theorem criterion (x y z : Nat) (h : test «rabbi-helbo» «king-solomon» x y z) :
    8≤x ∨ 8≤y ∨ 8≤z := by
  simp [test,«rabbi-helbo»,«king-solomon»] at * <;> grind

theorem boundary (x y z : Nat) (h : test «rabbi-helbo» «king-solomon» x y z) :
    x≤8 ∧ y≤8 ∧ z≤8 ↔ x=8 ∧ y=8 ∧ z=8 := by
  simp [test,«rabbi-helbo»,«king-solomon»] at * <;> grind

end Talmud.FastDayPrayerCorrespondence
