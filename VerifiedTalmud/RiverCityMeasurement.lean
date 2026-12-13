import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 5:1:12. Rav’s report distinguishes a three-handbreadth gap from four subject to the river width limit.
MODEL: Restrict to the intermediate slope supplied in the discussion. Express width and the limit in common units, keeping the remainder symbolic.
-/
namespace Talmud.RiverCityMeasurement
open Catalog

def test (v : Person) (gap width limit : Nat) := v=«rav» ∧ gap=3 ∧ width≤limit

theorem criterion (g w l : Nat) (h : g=3 ∨ g=4) :
    ¬test «rav» g w l ↔ g=4 ∨ l<w := by
  simp [test] at * <;> grind

theorem boundary (g w l k : Nat) (h : test «rav» g w l) :
    test «rav» g (w+k) l ↔ k≤l-w := by
  simp [test] at * <;> grind

end Talmud.RiverCityMeasurement
