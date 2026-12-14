import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 50b:6-7. The attempt to carry an a fortiori result into juxtaposition invokes Rav Pappa’s transmission premise and Rabbi Yohanan’s contrast.
MODEL: Let p and j grant the respective premises. With the school’s comparison fixed, model what follows for c, without denying c when proof is missing.
-/
namespace Talmud.AnalogyDependency
open Catalog

def test (v w : Person) (p j c : Prop) := v=«rav-pappa» ∧ w=«rabbi-yochanan-b-napacha» ∧ (p ∧ j → c)

theorem criterion (j c : Prop) :
    test «rav-pappa» «rabbi-yochanan-b-napacha» False j c ∧ ¬test «rav-pappa» «rabbi-yochanan-b-napacha» True j c ↔ j ∧ ¬c := by
  simp [test,«rav-pappa»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (p j : Prop) :
    test «rav-pappa» «rabbi-yochanan-b-napacha» p j True ∧ test «rav-pappa» «rabbi-yochanan-b-napacha» p j False ↔ ¬p ∨ ¬j := by
  simp [test,«rav-pappa»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.AnalogyDependency
