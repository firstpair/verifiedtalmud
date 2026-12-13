import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 102b:17-20. Rav Hisda infers residence with the mother, challenged by a possible special case of a minor.
MODEL: Compare the general explanation with a minority-specific protective explanation, holding maternal residence as the observed outcome without asserting a contemporary rule.
-/
namespace Talmud.DaughterResidenceInference
open Catalog

def test (v : Person) (g m r : Prop) := v=«rav-chisda» ∧ ((r ↔ g ∨ m))

theorem criterion (g m : Prop) (_q : test «rav-chisda» g m True) :
    test «rav-chisda» g False True ↔ g := by
  simp [test] at * <;> grind

theorem boundary (m r : Prop) :
    test «rav-chisda» True m r ∧ test «rav-chisda» False m r ↔ m ∧ r := by
  simp [test] at * <;> grind

end Talmud.DaughterResidenceInference
