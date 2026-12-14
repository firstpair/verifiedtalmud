import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 17b:8-10. The two case families pair the court’s liability with the individual’s provisional offering.
MODEL: Compare their classifications for the listed commands only, with each procedure’s separate factual prerequisites already satisfied.
-/
namespace Talmud.ParallelLiabilityScreens
open Catalog

def test (n c p : Prop) := (c ↔ n) ∧ (p ↔ n)

theorem criterion (n c p : Prop) (q : test n c p) :
    (c ↔ p) ∧ ¬test (¬n) c p := by
  simp [test] at * <;> grind

theorem boundary (n c p : Prop) (q : test n c p) :
    test (¬n) (¬c) (¬p) ∧ ¬test n (¬c) p := by
  simp [test] at * <;> grind

end Talmud.ParallelLiabilityScreens
