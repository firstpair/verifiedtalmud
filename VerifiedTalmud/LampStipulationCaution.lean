import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 3:7:11. Rav Hisda’s report explains why Rabbi Shimon can accept stipulation yet restrict the listed vessels.
MODEL: Track a stipulation and the additional concern specific to the vessels, holding extinguishment fixed.
-/
namespace Talmud.LampStipulationCaution
open Catalog

def test (v w : Person) (s r : Prop) := v=«rav-chisda» ∧ w=«shimon-bar-yochai» ∧ (s ∧ ¬r)

theorem criterion (s r : Prop) :
    test «rav-chisda» «shimon-bar-yochai» s False ∧ ¬test «rav-chisda» «shimon-bar-yochai» s r ↔ s ∧ r := by
  simp [test,«rav-chisda»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (s r a : Prop) :
    test «rav-chisda» «shimon-bar-yochai» s (r ∨ a) ↔ test «rav-chisda» «shimon-bar-yochai» s r ∧ test «rav-chisda» «shimon-bar-yochai» s a := by
  simp [test,«rav-chisda»,«shimon-bar-yochai»] at * <;> grind

end Talmud.LampStipulationCaution
