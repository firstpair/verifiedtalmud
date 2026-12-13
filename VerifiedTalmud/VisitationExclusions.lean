import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 41a:10. Shmuel restricts visits by a fever condition. The discussion lists three excluded complaints.
MODEL: Test the logical effect of taking the exclusions together with the initial condition. No guidance on visiting or medical care.
-/
namespace Talmud.VisitationExclusions
open Catalog

def test (v : Person) (fever bowel eye head combined : Prop) := v=«shmuel-(amora)» ∧ fever ∧ (combined → ¬bowel ∧ ¬eye ∧ ¬head)

theorem criterion (f b e h : Prop) :
    test «shmuel-(amora)» f b e h False ∧ ¬test «shmuel-(amora)» f b e h True ↔ f ∧ (b ∨ e ∨ h) := by
  simp [test] at * <;> grind

theorem boundary (f b e h : Prop) :
    test «shmuel-(amora)» f b e h True ↔ test «shmuel-(amora)» f b False False True ∧ test «shmuel-(amora)» f False e h True := by
  simp [test] at * <;> grind

end Talmud.VisitationExclusions
