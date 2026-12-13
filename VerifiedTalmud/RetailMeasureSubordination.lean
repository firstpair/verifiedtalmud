import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 2:4:3. Rabbi Meir and Rabbi Ḥiyya subordinate an incidental small measure to ordinary wholesale practice.
MODEL: Contrast habitual and transaction-specific classifications for a wholesale good. Do not extend to the separately discussed bakery exception.
-/
namespace Talmud.RetailMeasureSubordination
open Catalog

def test (v : Person) (u x : Prop) := (v=«rabbi-meir» ∨ v=«rabbi-chiyya») ∧ (x ∨ u)

theorem criterion (u x : Prop) :
    test «rabbi-meir» u x ∧ ¬test «rabbi-chiyya» False x ↔ u ∧ ¬x := by
  simp [test,«rabbi-meir»,«rabbi-chiyya»] at * <;> grind

theorem boundary (u x y : Prop) (h : ¬(x ↔ y)) :
    (test «rabbi-meir» u x ↔ test «rabbi-chiyya» u y) ↔ u := by
  simp [test,«rabbi-meir»,«rabbi-chiyya»] at * <;> grind

end Talmud.RetailMeasureSubordination
