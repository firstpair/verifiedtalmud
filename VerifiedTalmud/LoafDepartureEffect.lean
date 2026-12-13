import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 47a:14-16. Rav Sheshet locates the disagreement in the effect of sprinkling on loaves already taken out rather than in their prior consecration.
MODEL: In the stated departure case track the contested piggul consequence. Require prior sanctity and the disqualifying time intention, leaving all other conditions fixed.
-/
namespace Talmud.LoafDepartureEffect
open Catalog

def test (v : Person) (s t : Prop) := s ∧ t ∧ v=«rabbi-akiva»

theorem criterion (s t : Prop) :
    ¬(test «rabbi-eliezer-b-hyrcanus» s t ↔ test «rabbi-akiva» s t) ↔ s ∧ t := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at * <;> grind

theorem boundary (s t : Prop) :
    (¬test «rabbi-akiva» s t ∧ ¬test «rabbi-akiva» s (¬t)) ↔ ¬s := by
  simp [test] at * <;> grind

end Talmud.LoafDepartureEffect
