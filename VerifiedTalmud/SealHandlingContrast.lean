import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Beitzah 5:2:14. The Sages agree with Rabbi Meir in the cited comparison of seals on a festival and on the Sabbath.
MODEL: Within the listed acts let f mean festival, c a vessel rather than a ground fixture and l mere loosening. Compare only the listed permissions.
-/
namespace Talmud.SealHandlingContrast
open Catalog

def test (v : Person) (f c l : Prop) := v=«rabbi-meir» ∧ (f ∨ c ∨ l)

theorem criterion (c l : Prop) :
    test «rabbi-meir» True c l ∧ ¬test «rabbi-meir» False c l ↔ ¬c ∧ ¬l := by
  simp [test] at * <;> grind

theorem boundary (f l : Prop) :
    test «rabbi-meir» f True l ∧ ¬test «rabbi-meir» f False l ↔ ¬f ∧ ¬l := by
  simp [test] at * <;> grind

end Talmud.SealHandlingContrast
