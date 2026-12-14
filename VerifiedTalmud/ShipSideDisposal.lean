import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 100b:11. Rav Nahman bar Yitzhak and Rav Hiyya bar Avin discuss the separate route for discharge from a ship.
MODEL: To clear the two stated objections require avoiding the drawing site and indirect transfer in a karmelit. No extension to other transfers.
-/
namespace Talmud.ShipSideDisposal
open Catalog

def test (v w : Person) (s i d : Prop) := v=«rav-nahman-b-yitzhak» ∧ w=«rav-hiyya-b-avin» ∧ (¬s ∧ i ∧ d)

theorem criterion (s i d : Prop) (h : test «rav-nahman-b-yitzhak» «rav-hiyya-b-avin» s i d) :
    ¬test «rav-nahman-b-yitzhak» «rav-hiyya-b-avin» s (¬i) d ∧ ¬test «rav-nahman-b-yitzhak» «rav-hiyya-b-avin» (¬s) i d := by
  simp [test,«rav-nahman-b-yitzhak»,«rav-hiyya-b-avin»] at * <;> grind

theorem boundary (s i d : Prop) :
    test «rav-nahman-b-yitzhak» «rav-hiyya-b-avin» False i d ∧ ¬test «rav-nahman-b-yitzhak» «rav-hiyya-b-avin» s i d ↔ s ∧ i ∧ d := by
  simp [test,«rav-nahman-b-yitzhak»,«rav-hiyya-b-avin»] at * <;> grind

end Talmud.ShipSideDisposal
