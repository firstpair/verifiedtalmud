import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 9b:4-5. Rav Sheshet proposes derivation from garments and Rav Ahadvoi supplies explicit sources for both examples.
MODEL: Test the explanatory necessity of garment inference with independent evidence for each example. The two garment premises are given.
-/
namespace Talmud.ImpurityInferenceAlternatives
open Catalog

def test (v w : Person) (g c s : Prop) := v=«rav-sheshet» ∧ w=«rav-achadvoi-b-ami» ∧ ((g ∨ c) ∧ (g ∨ s))

theorem criterion (c s : Prop) :
    test «rav-sheshet» «rav-achadvoi-b-ami» True c s ∧ ¬test «rav-sheshet» «rav-achadvoi-b-ami» False c s ↔ ¬c ∨ ¬s := by
  simp [test,«rav-sheshet»,«rav-achadvoi-b-ami»] at * <;> grind

theorem boundary (g : Prop) :
    test «rav-sheshet» «rav-achadvoi-b-ami» g True True ∧ (test «rav-sheshet» «rav-achadvoi-b-ami» g True False ↔ g) ∧ (test «rav-sheshet» «rav-achadvoi-b-ami» g False True ↔ g) := by
  simp [test,«rav-sheshet»,«rav-achadvoi-b-ami»] at * <;> grind

end Talmud.ImpurityInferenceAlternatives
