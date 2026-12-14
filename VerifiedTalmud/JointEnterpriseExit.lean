import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 105a:3-4. Rava lists successive objections to forced division including a continued preference for joint management.
MODEL: Isolate the objections when profits alone or principal too would be divided, and a proposed loss guarantee may meet the shared risk concern. Preserve the distinct joint-fortune argument.
-/
namespace Talmud.JointEnterpriseExit
open Catalog

def test (v : Person) (p g j : Prop) := v=«rava» ∧ (¬p ∨ ¬g ∨ j)

theorem criterion (p g : Prop) :
    test «rava» p g True ∧ ¬test «rava» p g False ↔ p ∧ g := by
  simp [test] at * <;> grind

theorem boundary (p j : Prop) :
    test «rava» p False j ∧ ¬test «rava» p True j ↔ p ∧ ¬j := by
  simp [test] at * <;> grind

end Talmud.JointEnterpriseExit
