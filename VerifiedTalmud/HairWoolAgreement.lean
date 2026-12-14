import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 57b:5-8. Rav Nahman reports agreement on hair, while Rabbi Yehuda and the Sages differ about wool.
MODEL: Restrict to strings of these two materials. Compare the inference from an explicit permission for hair together with exclusion of wool.
-/
namespace Talmud.HairWoolAgreement
open Catalog

def test (v : Person) (h p r : Prop) := v=«rabbi-yehudah-b-ilai» ∧ p ∧ r ∨ v=«rav-nachman-b-yaakov» ∧ p ∧ (r ↔ h)

theorem criterion (h p r : Prop) :
    test «rav-nachman-b-yaakov» h p r ∧ ¬test «rabbi-yehudah-b-ilai» h p r ↔ p ∧ ¬h ∧ ¬r := by
  simp [test,«rabbi-yehudah-b-ilai»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (h p r : Prop) :
    test «rabbi-yehudah-b-ilai» h p r ∧ test «rav-nachman-b-yaakov» h p r ↔ h ∧ p ∧ r := by
  simp [test,«rabbi-yehudah-b-ilai»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.HairWoolAgreement
