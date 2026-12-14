import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 13a:18-20. Rav Pappa and Rav Nahman bar Yitzhak challenge equating reuse with Torah-scroll use.
MODEL: Compare absence of conflicting personal designation with existence of prior designation for the rite. Model the two proposed explanations independently without resolving either.
-/
namespace Talmud.ScrollDesignationCountermodels
open Catalog

def test (v : Person) (p r : Prop) := (v=«rav-pappa» ∧ ¬p) ∨ (v=«rav-nahman-b-yitzhak» ∧ r)

theorem criterion (p r : Prop) :
    test «rav-pappa» p r ∧ ¬test «rav-nahman-b-yitzhak» p r ↔ ¬p ∧ ¬r := by
  simp [test,«rav-pappa»,«rav-nahman-b-yitzhak»] at * <;> grind

theorem boundary (p r : Prop) :
    test «rav-nahman-b-yitzhak» p r ∧ ¬test «rav-pappa» p r ↔ p ∧ r := by
  simp [test,«rav-pappa»,«rav-nahman-b-yitzhak»] at * <;> grind

end Talmud.ScrollDesignationCountermodels
