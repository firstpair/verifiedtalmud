import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 49b:9-10. Rav relies on affirmative and negative formulations while Shmuel objects that a future version is unavailable.
MODEL: In the exempt bailee cases model the disputed utterance liability by the two wording requirements, holding the other requirements fixed. The future condition is additional to polarity.
-/
namespace Talmud.BaileeUtteranceShapes
open Catalog

def test (v : Person) (p f : Prop) := p ∧ (v=«rav» ∨ v=«shmuel-(amora)» ∧ f)

theorem criterion (p f : Prop) :
    test «rav» p f ∧ ¬test «shmuel-(amora)» p f ↔ p ∧ ¬f := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (p f : Prop) :
    (test «shmuel-(amora)» p f ∨ test «shmuel-(amora)» p (¬f)) ↔ test «rav» p f := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.BaileeUtteranceShapes
