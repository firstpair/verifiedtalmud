import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 8:2:4. Rabbi Yehoshua ben Levi supports the lower reading in the two reports concerning the residual threshold.
MODEL: Represent only attainment of the stated minimum in the upper and lower positions. Compare the reported textual criteria, not any physical procedure.
-/
namespace Talmud.LowerSideReading
open Catalog

def test (v : Person) (r u l : Prop) := v=«rabbi-yehoshua-b-levi» ∧ (r ∧ l ∨ ¬r ∧ u)

theorem criterion (u l : Prop) :
    (test «rabbi-yehoshua-b-levi» True u l ↔ test «rabbi-yehoshua-b-levi» False u l) ↔ (u ↔ l) := by
  simp [test] at * <;> grind

theorem boundary (r u l : Prop) (q : test «rabbi-yehoshua-b-levi» r u l) :
    test «rabbi-yehoshua-b-levi» (¬r) u l ↔ u ∧ l := by
  simp [test] at * <;> grind

end Talmud.LowerSideReading
