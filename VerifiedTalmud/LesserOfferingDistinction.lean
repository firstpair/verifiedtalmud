import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 112b:4-5. Rabbi Yose the Galilean’s ownership account leads to a suggested contrast between lesser and most sacred offerings.
MODEL: Test the proposed redemption of higher sanctity offerings against the explicit exception of the sin offering whose owner died. Restrict the model to the two named impediments and infer no general permission beyond the argument.
-/
namespace Talmud.LesserOfferingDistinction
open Catalog

def test (v : Person) (l s d : Prop) := v=«rabbi-yose-hagelili» ∧ (¬l ∧ ¬(s ∧ d))

theorem criterion (l s d : Prop) :
    (¬l ∧ ¬test «rabbi-yose-hagelili» l s d) ↔ ¬l ∧ s ∧ d := by
  simp [test] at * <;> grind

theorem boundary (l s d : Prop) (q : ¬test «rabbi-yose-hagelili» l s d) :
    (test «rabbi-yose-hagelili» False s d ↔ ¬(s ∧ d)) ∧ (test «rabbi-yose-hagelili» l s False → l=False ∧ s) := by
  simp [test] at * <;> grind

end Talmud.LesserOfferingDistinction
