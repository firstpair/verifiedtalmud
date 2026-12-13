import VerifiedTalmud.Catalog

namespace Talmud.TwoWorldLetters
open Catalog

/- SOURCE: Jerusalem Talmud Chagigah 2:1:15.
MODELING: Use Johanan’s two-letter argument with He and Yud as exclusive alternatives for each world. The bracketed distribution premise assigns them once each. -/

def partitioned (p : Person) (presentHe : Prop) (futureHe : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (presentHe ↔ ¬futureHe)

def evidence (presentHe : Prop) := presentHe

theorem residualAssignment (presentHe : Prop) (futureHe : Prop) : partitioned «rabbi-yochanan-b-napacha» presentHe futureHe → evidence presentHe → ¬futureHe := by
  unfold partitioned evidence at *
  grind

theorem sensitivity (presentHe : Prop) (futureHe : Prop) : partitioned «rabbi-yochanan-b-napacha» presentHe futureHe ∧ ¬evidence presentHe ↔ ¬presentHe ∧ futureHe := by
  unfold partitioned evidence at *
  grind

end Talmud.TwoWorldLetters
