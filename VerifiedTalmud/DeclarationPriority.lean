import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 48b:7-8. Rav Huna explains the endorsements by Rabba bar bar Ḥana through a counterfactual without the prior declaration.
MODEL: Track the sale’s effectiveness given an otherwise effective instrument. Do not treat witnessing the deed as defeating a declaration.
-/
namespace Talmud.DeclarationPriority
open Catalog

def test (v : Person) (signer : Person) (sale notice : Prop) := v=«rav-huna» ∧ signer=«rabbah-bar-bar-chanah» ∧ sale ∧ ¬notice

theorem defeat (s n : Prop) :
    (test «rav-huna» «rabbah-bar-bar-chanah» s False ∧ ¬test «rav-huna» «rabbah-bar-bar-chanah» s n) ↔ s ∧ n := by
  simp [test,«rav-huna»,«rabbah-bar-bar-chanah»] at * <;> grind

theorem distinct (s n : Prop) :
    (¬test «rav-huna» «rabbah-bar-bar-chanah» s n ∧ ¬test «rav-huna» «rabbah-bar-bar-chanah» s (¬n)) ↔ ¬s := by
  simp [test,«rav-huna»,«rabbah-bar-bar-chanah»] at * <;> grind

end Talmud.DeclarationPriority
