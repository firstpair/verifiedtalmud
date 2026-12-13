import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 80a:20-24. Shmuel’s permission in the absence of prior knowledge is restricted to an impediment to neighbors and compared to a habitual participant.
MODEL: Test the two grounds on the same hypothetical household. Impediment and habitual participation are separate inputs, not assumed equivalent.
-/
namespace Talmud.NeighborhoodEruvEffect
open Catalog

def test (v : Person) (r i h : Prop) := v=«shmuel-(amora)» ∧ (r ∧ i ∨ ¬r ∧ h)

theorem criterion (i h : Prop) :
    (test «shmuel-(amora)» True i h ↔ test «shmuel-(amora)» False i h) ↔ (i ↔ h) := by
  simp [test] at * <;> grind

theorem boundary (i h : Prop) :
    test «shmuel-(amora)» True i h ∧ ¬test «shmuel-(amora)» False i h ↔ i ∧ ¬h := by
  simp [test] at * <;> grind

end Talmud.NeighborhoodEruvEffect
