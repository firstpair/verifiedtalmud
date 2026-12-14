import VerifiedTalmud.Catalog

namespace Talmud.StudyPostureTransition
open Catalog

/- SOURCE: Megillah 21a:16.
MODELING: Use an ordinal timeline from the era of Moses to the change after Gamliel. The report of seated learning after the change is not a ban on standing. -/

def earlier (p : Person) (start : Nat) (transition : Nat) (lesson : Nat) (seated : Prop) := p=«moses» ∧ start≤lesson ∧ (lesson<transition → ¬seated)

theorem datingSeatedStudy (start : Nat) (transition : Nat) (lesson : Nat) (seated : Prop) : earlier «moses» start transition lesson seated → seated → transition≤lesson := by
  unfold earlier at *
  grind

theorem datingStandingStudy (start : Nat) (transition : Nat) (lesson : Nat) : start≤lesson → (earlier «moses» start transition lesson True ↔ transition≤lesson) ∧ earlier «moses» start transition lesson False := by
  unfold earlier at *
  grind

end Talmud.StudyPostureTransition
