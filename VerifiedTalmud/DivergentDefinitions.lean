import VerifiedTalmud.Catalog

namespace Talmud.DivergentDefinitions
open Catalog

/- SOURCE: Yevamot 61b:8.
MODELING: Contrast Yehuda’s stated condition with the Sages’ three categories as independent legal predicates. No claims about their real-world frequencies. -/

def judah (p : Person) (condition : Prop) := p=«rabbi-yehudah-b-ilai» ∧ condition

def sages (convert : Prop) (freed : Prop) (other : Prop) := convert ∨ freed ∨ other

theorem necessaryInclusion (condition : Prop) (convert : Prop) (freed : Prop) (other : Prop) : ¬convert → ¬freed → judah «rabbi-yehudah-b-ilai» condition → (sages convert freed other ↔ other) := by
  unfold judah sages at *
  grind

theorem possibleDisagreement  : (judah «rabbi-yehudah-b-ilai» True ∧ ¬sages False False False) ∧ (sages True False False ∧ ¬judah «rabbi-yehudah-b-ilai» False) := by
  unfold judah sages at *
  grind

end Talmud.DivergentDefinitions
