import VerifiedTalmud.Catalog

namespace Talmud.OpposedDeclarations
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 3:10:1–2.
MODELING: Mana argues from Meir’s disagreement in a prior case. Test only the inference to a new disagreement, conditional on accepting the stronger analogy. Preserve Yose’s contrary assessment. -/

def required (p : Person) (prior : Prop) (stronger : Prop) := p=«rabbi-meir» ∧ (prior ∧ stronger)

theorem criterion (prior : Prop) (stronger : Prop) (h : prior) : ¬required «rabbi-meir» prior stronger ↔ ¬stronger := by
  unfold required at *
  grind

theorem consequence (prior : Prop) (stronger : Prop) (agrees : Prop) (h : agrees) : (required «rabbi-meir» prior stronger → ¬agrees) ↔ ¬prior ∨ ¬stronger := by
  unfold required at *
  grind

end Talmud.OpposedDeclarations
