import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 4:1:8. Rav’s two reports differ on whether the rule against nullification extends to accessories.
MODEL: Use the passage’s inference from accessories to the object, excluding the separate rule about scattered stones.
-/
namespace Talmud.AccessoryInference
open Catalog

def test (v : Person) (a o e : Prop) := v=«rav» ∧ ((a → o) ∧ (e → a) ∧ (¬e → o ∧ ¬a))

theorem criterion (a o e : Prop) (h : test «rav» a o e) :
    o ∧ (a ↔ e) := by
  simp [test] at * <;> grind

theorem boundary (a o : Prop) :
    ¬(test «rav» a o True ∧ test «rav» a o False) ∧ ((test «rav» a o True ∨ test «rav» a o False) ↔ o) := by
  simp [test] at * <;> grind

end Talmud.AccessoryInference
