import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 18a:7-9. The study hall and the subsequent change of location answer two stages of the objection about disposal.
MODEL: Model the passage’s stated concern only where a relevant passerby is expected at the original place or the original effect is assumed to persist after sweeping. This is a historical rationale, not a medical claim.
-/
namespace Talmud.ClippingsVenueException
open Catalog

def test (p s o c : Prop) := p ∨ (s ∧ o ∧ ¬c)

theorem criterion (p s o c : Prop) :
    test p s o False ∧ ¬test p s o c ↔ ¬p ∧ s ∧ o ∧ c := by
  simp [test] at * <;> grind

theorem boundary (p s : Prop) :
    (test p s True True ↔ test p s False False) ∧ (test p s True False ↔ p ∨ s) := by
  simp [test] at * <;> grind

end Talmud.ClippingsVenueException
