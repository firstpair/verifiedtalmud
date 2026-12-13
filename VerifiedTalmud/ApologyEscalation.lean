import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 8:7:6. Samuel requires an admission and, if not accepted, a further appeal before others.
MODEL: Restrict to a living neighbor. Track completion of these procedural steps without predicting forgiveness.
-/
namespace Talmud.ApologyEscalation
open Catalog

def test (v : Person) (admitted accepted publicAppeal : Prop) := v=«shmuel-(amora)» ∧ admitted ∧ (¬accepted → publicAppeal)

theorem criterion (a p : Prop) :
    test «shmuel-(amora)» a True p ∧ ¬test «shmuel-(amora)» a False p ↔ a ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (a p : Prop) :
    (∀ response, test «shmuel-(amora)» a response p) ↔ a ∧ p := by
  constructor
  · intro k
    simpa [test] using k False
  · intro k r
    simp [test] at * <;> grind

end Talmud.ApologyEscalation
