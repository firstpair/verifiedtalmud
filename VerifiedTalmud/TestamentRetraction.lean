import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 19b:9-11. Rav Zevid contrasts the testator’s power to revoke with the son’s inability to confer the same priority.
MODEL: Compare the risk from a prior grant in this explanation only. Absence of this risk alone does not license return.
-/
namespace Talmud.TestamentRetraction
open Catalog

def test (v : Person) (testator prior : Prop) := v=«rav-zevid» ∧ prior ∧ ¬testator

theorem distinguish (p : Prop) :
    ¬(test «rav-zevid» True p ↔ test «rav-zevid» False p) ↔ p := by
  simp [test] at * <;> grind

theorem multiple (t a b : Prop) :
    test «rav-zevid» t (a ∨ b) ↔ test «rav-zevid» t a ∨ test «rav-zevid» t b := by
  simp [test] at * <;> grind

end Talmud.TestamentRetraction
