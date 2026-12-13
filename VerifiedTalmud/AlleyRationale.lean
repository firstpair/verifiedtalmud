import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 74b:4-6. Abaye considers explaining Rav’s alley ruling solely by missing structural prerequisites. Rav Yosef extends the report to a courtyard.
MODEL: Model only the proposed explanation, holding the window arrangement fixed.
-/
namespace Talmud.AlleyRationale
open Catalog

def test (v : Person) (alley lacks : Prop) := v=«rav» ∧ alley ∧ lacks

theorem failure (a l : Prop) :
    (¬test «rav» a l ∧ l) ↔ ¬a ∧ l := by
  simp [test] at * <;> grind

theorem inadequate (l : Prop) :
    ¬(test «rav» True l ∧ test «rav» False l) ∧ (test «rav» True l ↔ l) := by
  simp [test] at * <;> grind

end Talmud.AlleyRationale
