import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 37b:5-6. Rav prompts the creditor about a lost prosbol and Rav Nahman accepts the lost-document claim.
MODEL: Separate spontaneous testimony from truthful testimony elicited only if asked. No claim that a prompt alone establishes credibility.
-/
namespace Talmud.LostProsbolPrompt
open Catalog

def test (v w : Person) (s p q : Prop) := v=«rav» ∧ w=«rav-nachman-b-yaakov» ∧ (s ∨ p ∧ q)

theorem criterion (s q : Prop) :
    test «rav» «rav-nachman-b-yaakov» s True q ∧ ¬test «rav» «rav-nachman-b-yaakov» s False q ↔ ¬s ∧ q := by
  simp [test,«rav»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (s p q : Prop) :
    test «rav» «rav-nachman-b-yaakov» s p q ∧ test «rav» «rav-nachman-b-yaakov» s p (¬q) ↔ s := by
  simp [test,«rav»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.LostProsbolPrompt
