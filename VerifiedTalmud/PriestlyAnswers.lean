import VerifiedTalmud.Catalog

namespace Talmud.PriestlyAnswers
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 5:2:8.
MODELING: Abba bar Kahana's reading denies transmission by both routes. Encode the questioners' yes or no replies separately from whether each was correct. -/

def grading (p : Person) (shift : Prop) (slight : Prop) (firstRight : Prop) (secondRight : Prop) := p=«rebbi-abba-b-kahana» ∧ (firstRight ↔ ¬shift) ∧ (secondRight ↔ ¬slight)

theorem reconstructingTheAnswers (shift : Prop) (slight : Prop) (firstRight : Prop) (secondRight : Prop) : grading «rebbi-abba-b-kahana» shift slight firstRight secondRight → (firstRight ∧ ¬secondRight ↔ ¬shift ∧ slight) := by
  unfold grading at *
  grind

theorem limitsOfUniformity (shift : Prop) (slight : Prop) (firstRight : Prop) (secondRight : Prop) : grading «rebbi-abba-b-kahana» shift slight firstRight secondRight → (shift ↔ slight) → (firstRight ↔ secondRight) := by
  unfold grading at *
  grind

end Talmud.PriestlyAnswers
