import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 4:4:2. Rabbi Yaakov bar Idi excludes coercion. The discussion contrasts the beginning with the end.
MODEL: Test why an ending cannot determine the original condition in the two mixed cases. The priestly-household case is distinct.
-/
namespace Talmud.InconclusiveWater
open Catalog

def test (v : Person) (initialCoercion laterCoercion excluded : Prop) := v=«rabbi-yaakov-b-idi» ∧ (excluded ↔ initialCoercion) ∧ ¬(initialCoercion ↔ laterCoercion)

theorem criterion (i l e : Prop) (h : test «rabbi-yaakov-b-idi» i l e) :
    (e ↔ ¬l) ∧ (¬e ↔ l) := by
  simp [test] at * <;> grind

theorem boundary (i l e a b : Prop) (h : test «rabbi-yaakov-b-idi» i l e) (k : test «rabbi-yaakov-b-idi» a l b) :
    (i ↔ a) ∧ (e ↔ b) := by
  simp [test] at * <;> grind

end Talmud.InconclusiveWater
