import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 51a:15-17. Ravina cites Rabbi Shimon’s shearing exemption to answer the apparent exception to the implication from fleece dues to gifts.
MODEL: Take a case otherwise owing fleece dues f, with no gifts g and a tereifa exemption t. Test the original implication and distinguish a counterexample from a merely exempt case.
-/
namespace Talmud.TereifaUniversalCounterexample
open Catalog

def test (v : Person) (t f g : Prop) := v=«shimon-bar-yochai» ∧ (((f ∧ ¬t) → g))

theorem criterion (f g : Prop) :
    test «shimon-bar-yochai» True f g ∧ ¬test «shimon-bar-yochai» False f g ↔ f ∧ ¬g := by
  simp [test] at * <;> grind

theorem boundary (t g : Prop) :
    (test «shimon-bar-yochai» t True g ↔ test «shimon-bar-yochai» t False g) ↔ t ∨ g := by
  simp [test] at * <;> grind

end Talmud.TereifaUniversalCounterexample
