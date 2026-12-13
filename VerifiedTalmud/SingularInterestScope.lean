import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 71a:18-19. Rav Nahman bar Yitzhak reconciles the singular prohibition with the permission for a resident alien.
MODEL: Within the two referents classify the prohibition as covering at least one. The singular excludes joint coverage, while permission rules out the second referent. Model p as presence of the permission premise.
-/
namespace Talmud.SingularInterestScope
open Catalog

def test (v : Person) (s j g p : Prop) := v=«rav-nahman-b-yitzhak» ∧ ((j ∨ g) ∧ (s → ¬(j ∧ g)) ∧ (p → ¬g))

theorem criterion (s j g : Prop) (h : test «rav-nahman-b-yitzhak» s j g True) :
    j ∧ test «rav-nahman-b-yitzhak» True j g True := by
  simp [test] at * <;> grind

theorem boundary (j g : Prop) (h : test «rav-nahman-b-yitzhak» True j g False) :
    (test «rav-nahman-b-yitzhak» True j g True ↔ j) ∧ test «rav-nahman-b-yitzhak» True g j False := by
  simp [test] at * <;> grind

end Talmud.SingularInterestScope
