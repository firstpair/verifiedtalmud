import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 56a:18. The dialogue objects either to an improper royal greeting or to a late appearance if the title is right.
MODEL: Test the two objections conditionally, keeping the king’s identity unassigned.
-/
namespace Talmud.RoyalGreetingDilemma
open Catalog

def test (k g l : Prop) := (¬k ∧ g) ∨ (k ∧ l)

theorem criterion (g l : Prop) :
    (∀ k, test k g l) ↔ g ∧ l := by
  constructor
  · intro hq
    have h1 := hq True
    have h2 := hq False
    simp [test] at h1 h2
    grind
  · simp [test] <;> grind

theorem boundary (k g l : Prop) (h : test k g l) (q : ¬l) :
    ¬k ∧ g ∧ ¬test True g l := by
  simp [test] at * <;> grind

end Talmud.RoyalGreetingDilemma
