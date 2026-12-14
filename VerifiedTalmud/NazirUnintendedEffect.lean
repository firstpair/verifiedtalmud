import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 50b:1. The passage distinguishes permitted washing from prohibited combing.
MODEL: Compare a hypothetical blanket restriction on possible effects with a restriction only on certainty, as in the explanatory reading. Require certainty to imply possibility. A final flag selects the broader ban.
-/
namespace Talmud.NazirUnintendedEffect
open Catalog

def test (p c b : Prop) := (c → p) ∧ ¬c ∧ (b → ¬p)

theorem criterion (p c : Prop) :
    test p c False ∧ ¬test p c True ↔ p ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (p c : Prop) (h : c → p) :
    (test p c False ↔ test p c True) ↔ (p ↔ c) := by
  simp [test] at * <;> grind

end Talmud.NazirUnintendedEffect
