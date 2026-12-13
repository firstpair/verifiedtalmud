import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 1:9:2. Zeira invokes a specific doubtful transgression avoided and Yose ben Abun a chosen commandment never breached.
MODEL: Compare proposed explanations for crediting forbearance. Do not infer that they are exhaustive moral criteria.
-/
namespace Talmud.ForbearanceConditions
open Catalog

def test (v : Person) (occasion abstained chosen unbroken : Prop) := v=«rav-zera» ∧ occasion ∧ abstained ∨ v=«rebbi-yose-b-rebbu-abun» ∧ chosen ∧ unbroken

theorem criterion (o a c u : Prop) :
    test «rav-zera» o a c u ∧ ¬test «rebbi-yose-b-rebbu-abun» o a c u ↔ o ∧ a ∧ (¬c ∨ ¬u) := by
  simp [test,«rav-zera»,«rebbi-yose-b-rebbu-abun»] at * <;> grind

theorem boundary (a c : Prop) :
    (test «rav-zera» True a c True ↔ test «rebbi-yose-b-rebbu-abun» True a c True) ↔ (a ↔ c) := by
  simp [test,«rav-zera»,«rebbi-yose-b-rebbu-abun»] at * <;> grind

end Talmud.ForbearanceConditions
