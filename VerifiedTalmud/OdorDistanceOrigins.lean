import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 25a:5. Rav Huna measures four cubits from the source and Rav Hisda from where the odor ends.
MODEL: Use a single outward line in cubits and a fixed end of the odor. Test the distance requirements alone.
-/
namespace Talmud.OdorDistanceOrigins
open Catalog

def test (v : Person) (e x : Nat) := v=«rav-huna» ∧ 4≤x ∨ v=«rav-chisda» ∧ e+4≤x

theorem criterion (e x : Nat) :
    test «rav-huna» e x ∧ ¬test «rav-chisda» e x ↔ 4≤x ∧ x-4<e := by
  simp [test,«rav-huna»,«rav-chisda»] at * <;> grind

theorem boundary (e x k : Nat) (h : test «rav-huna» e x) :
    test «rav-chisda» e (x+k) ↔ e-(x-4)≤k := by
  simp [test,«rav-huna»,«rav-chisda»] at * <;> grind

end Talmud.OdorDistanceOrigins
