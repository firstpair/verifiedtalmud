import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 12b:7-8. Rabbi Yehuda locates the disagreement over earlier gifts in taking them separately.
MODEL: Hold earlier priestly gifts present. Let b mean accompaniment by the eligible gifts of the day, h the House of Hillel and p permission. Do not identify either school with a person.
-/
namespace Talmud.FestivalGiftBundling
open Catalog

def test (v : Person) (b h p : Prop) := v=«rabbi-yehudah-b-ilai» ∧ ((b → p) ∧ (¬b → (h ↔ p)))

theorem criterion (b p : Prop) :
    test «rabbi-yehudah-b-ilai» b True p ∧ test «rabbi-yehudah-b-ilai» b False p ↔ b ∧ p := by
  simp [test] at * <;> grind

theorem boundary (h p : Prop) :
    test «rabbi-yehudah-b-ilai» True h p ∧ ¬test «rabbi-yehudah-b-ilai» False h p ↔ ¬h ∧ p := by
  simp [test] at * <;> grind

end Talmud.FestivalGiftBundling
