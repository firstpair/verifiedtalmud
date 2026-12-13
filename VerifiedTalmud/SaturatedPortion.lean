import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 24a:16. Rava asks whether a fresh touch on an already impure portion transmits to the other half through the vessel.
MODEL: Compare saturation and renewal hypotheses conditionally. The other half starts clean. No decision of the question.
-/
namespace Talmud.SaturatedPortion
open Catalog

def test (v : Person) (joined touched prior saturated : Prop) := v=«rava» ∧ joined ∧ touched ∧ ¬(prior ∧ saturated)

theorem distinguish (j t p : Prop) :
    test «rava» j t p False ∧ ¬test «rava» j t p True ↔ j ∧ t ∧ p := by
  simp [test] at * <;> grind

theorem inverse (j t p s : Prop) (h : j ∧ t ∧ p) :
    ¬test «rava» j t p s ↔ s := by
  simp [test] at * <;> grind

end Talmud.SaturatedPortion
