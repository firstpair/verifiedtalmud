import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 30a:20-21. Rabbi Yehoshua ben Korha relaxes simultaneous observation while Rabbi Natan relaxes simultaneous hearing.
MODEL: Apply each relaxation separately against the otherwise strict baseline. Do not infer either authority’s view on the other axis.
-/
namespace Talmud.TestimonyTwoClocks
open Catalog

def test (v : Person) (o h : Prop) := (v=«rabbi-yehoshua-b-korha» ∧ h) ∨ (v=«rabbi-natan-habavli» ∧ o)

theorem criterion (o h : Prop) :
    (test «rabbi-yehoshua-b-korha» o h ∨ test «rabbi-natan-habavli» o h) ∧ ¬(test «rabbi-yehoshua-b-korha» o h ∧ test «rabbi-natan-habavli» o h) ↔ ¬(o ↔ h) := by
  simp [test,«rabbi-yehoshua-b-korha»,«rabbi-natan-habavli»] at * <;> grind

theorem boundary (o h : Prop) :
    ¬test «rabbi-yehoshua-b-korha» o h ∧ ¬test «rabbi-natan-habavli» o h ↔ ¬o ∧ ¬h := by
  simp [test,«rabbi-yehoshua-b-korha»,«rabbi-natan-habavli»] at * <;> grind

end Talmud.TestimonyTwoClocks
