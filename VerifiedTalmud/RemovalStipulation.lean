import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 67b:9-10. In a nonremoval locality Rav Pappa accepts an oral concession. Rav Sheshet son of Rav Idi requires acquisition and the conclusion follows him.
MODEL: Assume repayment and compare only a lender’s concession to removal.
-/
namespace Talmud.RemovalStipulation
open Catalog

def test (v : Person) (promise acquisition : Prop) := promise ∧ (v=«rav-pappa» ∨ acquisition)

theorem gap (p a : Prop) :
    (test «rav-pappa» p a ∧ ¬test «rav-sheshet-b-rav-idi» p a) ↔ p ∧ ¬a := by
  simp [test,«rav-pappa»,«rav-sheshet-b-rav-idi»] at * <;> grind

theorem curative (p a : Prop) :
    (¬test «rav-sheshet-b-rav-idi» p a ∧ test «rav-sheshet-b-rav-idi» p True) ↔ p ∧ ¬a := by
  simp [test,«rav-pappa»,«rav-sheshet-b-rav-idi»] at * <;> grind

end Talmud.RemovalStipulation
