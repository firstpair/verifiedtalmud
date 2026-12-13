import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 21a:10-11. Rav Nahman bar Yitzhak reports the reversed question comparing the ninth with substitutes.
MODEL: Test whether exclusion from the altar alone suffices to remove the doubt, without identifying the interlocutor. Both exclusions are in place. Let d denote sufficiency, n and s residual doubts.
-/
namespace Talmud.NinthSubstitutionParallel
open Catalog

def test (v : Person) (d n s : Prop) := v=«rav-nahman-b-yitzhak» ∧ ((d → ¬n) ∧ (d → ¬s))

theorem criterion (d n s : Prop) (q : test «rav-nahman-b-yitzhak» d n s) (k : ¬(n ↔ s)) :
    ¬d ∧ test «rav-nahman-b-yitzhak» d s n := by
  simp [test] at * <;> grind

theorem boundary (n s : Prop) :
    test «rav-nahman-b-yitzhak» False n s ∧ ¬test «rav-nahman-b-yitzhak» True n s ↔ n ∨ s := by
  simp [test] at * <;> grind

end Talmud.NinthSubstitutionParallel
