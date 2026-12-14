import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 2:3:15. Rabbi Hiyya distinguishes physical and moral meanings of living in the exchange at the bier.
MODEL: Represent moral life by righteousness, independent of physical life. Apply the verse’s denial of knowledge under each reading without asserting its converse.
-/
namespace Talmud.LivingDesignationContrast
open Catalog

def test (v : Person) (r k : Prop) := v=«rabbi-chiyya» ∧ ((¬r → ¬k))

theorem criterion (r l k : Prop) :
    test «rabbi-chiyya» r k ∧ ¬test «rabbi-chiyya» l k ↔ r ∧ ¬l ∧ k := by
  simp [test] at * <;> grind

theorem boundary (r l k : Prop) :
    (test «rabbi-chiyya» r k ↔ test «rabbi-chiyya» l k) ↔ ¬k ∨ (r ↔ l) := by
  simp [test] at * <;> grind

end Talmud.LivingDesignationContrast
