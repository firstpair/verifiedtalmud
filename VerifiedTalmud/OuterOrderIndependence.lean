import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 40a:11-12. Rav Nahman bar Yitzhak explains Rabbi Yehuda’s distinction between order and performance.
MODEL: Restrict to the white garments and the placements in the argument. Require all placements and require the given order for the inner case.
-/
namespace Talmud.OuterOrderIndependence
open Catalog

def test (v w : Person) (i c o : Prop) := v=«rav-nahman-b-yitzhak» ∧ w=«rabbi-yehudah-b-ilai» ∧ (c ∧ (i → o))

theorem criterion (c o : Prop) :
    test «rav-nahman-b-yitzhak» «rabbi-yehudah-b-ilai» False c o ∧ ¬test «rav-nahman-b-yitzhak» «rabbi-yehudah-b-ilai» True c o ↔ c ∧ ¬o := by
  simp [test,«rav-nahman-b-yitzhak»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (i o : Prop) :
    test «rav-nahman-b-yitzhak» «rabbi-yehudah-b-ilai» i True o ∧ ¬test «rav-nahman-b-yitzhak» «rabbi-yehudah-b-ilai» i False o ↔ ¬i ∨ o := by
  simp [test,«rav-nahman-b-yitzhak»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.OuterOrderIndependence
