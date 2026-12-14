import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 97a:2-3. Rav Huna bar Yehuda recalls a permitted kidney and Ravin bar Rav Adda a fish mixture referred for testing.
MODEL: Contrast a protective barrier with the need for a favorable taste finding. Use the English explanation of the kidney case. Do not merge the two reports into a single historical event.
-/
namespace Talmud.CompetingFlavorReports
open Catalog

def test (v : Person) (b t : Prop) := v=«rav-huna-bar-yehuda» ∧ b ∨ v=«ravin-b-rav-adda» ∧ t

theorem criterion (b t : Prop) :
    (test «rav-huna-bar-yehuda» b t ↔ test «ravin-b-rav-adda» b t) ↔ (b ↔ t) := by
  simp [test,«rav-huna-bar-yehuda»,«ravin-b-rav-adda»] at * <;> grind

theorem boundary (b t : Prop) (h : test «rav-huna-bar-yehuda» b t) :
    test «rav-huna-bar-yehuda» b (¬t) ∧ ¬(test «ravin-b-rav-adda» b (¬t) ↔ test «ravin-b-rav-adda» b t) := by
  simp [test,«rav-huna-bar-yehuda»,«ravin-b-rav-adda»] at * <;> grind

end Talmud.CompetingFlavorReports
