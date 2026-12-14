import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 33b:11-14. Rav Shimi bar Ashi distinguishes immersion from the remaining double uncertainty and answers a garment objection.
MODEL: Track immersion, independent garment contact and two successive grounds for doubt. Test the offered resolution only, not a general rule for uncertainty.
-/
namespace Talmud.DoubleDoubtGarments
open Catalog

def test (v : Person) (i g a b : Prop) := v=«rav-shimi-b-ashi» ∧ (i ∧ ¬g ∧ a ∧ b)

theorem criterion (i g a b : Prop) (h : test «rav-shimi-b-ashi» i g a b) :
    a ∧ b ∧ ¬test «rav-shimi-b-ashi» i True a b ∧ ¬test «rav-shimi-b-ashi» i g True False ∧ ¬test «rav-shimi-b-ashi» i g False True := by
  simp [test] at * <;> grind

theorem boundary (i g a b : Prop) :
    test «rav-shimi-b-ashi» True False a b ∧ ¬test «rav-shimi-b-ashi» i g a b ↔ a ∧ b ∧ (¬i ∨ g) := by
  simp [test] at * <;> grind

end Talmud.DoubleDoubtGarments
