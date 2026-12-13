import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 39b:4-5. Rav Hisda’s corrected report restricts the dispute to water in the ground, with Rabbi Yehuda distinguishing hot and cold.
MODEL: Track the hot-water flag h and the ground setting g. The switch c chooses Rav Hisda’s corrected scope instead of the initial report, applied to Rabbi Yehuda’s ruling for rinsing.
-/
namespace Talmud.RinsingLocationCorrection
open Catalog

def test (v w : Person) (c h g : Prop) := v=«rav-chisda» ∧ w=«rabbi-yehudah-b-ilai» ∧ ((c ∧ g ∧ ¬h) ∨ (¬c ∧ (g ∨ ¬h)))

theorem criterion (h g : Prop) :
    test «rav-chisda» «rabbi-yehudah-b-ilai» False h g ∧ ¬test «rav-chisda» «rabbi-yehudah-b-ilai» True h g ↔ (h ↔ g) := by
  simp [test,«rav-chisda»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (g : Prop) :
    test «rav-chisda» «rabbi-yehudah-b-ilai» False True g ∧ ¬test «rav-chisda» «rabbi-yehudah-b-ilai» True True g ↔ g := by
  simp [test,«rav-chisda»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.RinsingLocationCorrection
