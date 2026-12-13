import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 22a:5-7. Rav Huna’s report of Rav distinguishes the father’s authority to establish a restriction from the same-mouth argument.
MODEL: Track the restriction as established by independent testimony or a credited declaration. Model the same-mouth ground for clarification only when his declaration supplies the restriction alone.
-/
namespace Talmud.FatherDeclarationScope
open Catalog

def test (v w : Person) (d a i : Prop) := v=«rav-huna» ∧ w=«rav» ∧ (d ∧ a ∧ ¬i)

theorem criterion (d a i : Prop) (h : d ∧ a ∨ i) :
    ¬test «rav-huna» «rav» d a i ↔ i := by
  simp [test,«rav-huna»,«rav»] at * <;> grind

theorem boundary (d a i : Prop) (q : test «rav-huna» «rav» d a i) :
    ¬test «rav-huna» «rav» d False i ∧ ¬test «rav-huna» «rav» d a True ∧ d := by
  simp [test,«rav-huna»,«rav»] at * <;> grind

end Talmud.FatherDeclarationScope
