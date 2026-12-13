import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 105a:16-17. The discussion corrects Rav’s reported unsealed decree to one still open to reversal after sealing.
MODEL: For a community, compare insisting on absence of a seal with allowing a sealed but revocable decree. No claim of automatic reversal.
-/
namespace Talmud.CommunitySealCorrection
open Catalog

def test (v : Person) (s r p : Prop) := v=«rav» ∧ (¬s ∨ p ∧ r)

theorem criterion (s r : Prop) :
    test «rav» s r True ∧ ¬test «rav» s r False ↔ s ∧ r := by
  simp [test] at * <;> grind

theorem boundary (s p : Prop) (h : test «rav» s False p) :
    test «rav» s True (¬p) ∧ ¬s := by
  simp [test] at * <;> grind

end Talmud.CommunitySealCorrection
