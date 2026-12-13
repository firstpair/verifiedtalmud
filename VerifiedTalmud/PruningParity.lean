import VerifiedTalmud.Catalog

namespace Talmud.PruningParity
open Catalog

/- SOURCE: Bava Batra 60b:1–2.
MODELING: Yannai ties the order to his prior example. Order denotes obligation in this exchange, not observed compliance. -/

def test (p : Person) (judge : Prop) (order : Prop) := p=«rabbi-yannai» ∧ (judge → order) ∧ (¬judge → ¬order)

theorem reverseEvidence (judge : Prop) (order : Prop) : test «rabbi-yannai» judge order → order → judge := by
  unfold test at *
  grind

theorem noUnconditionalCommand (judge : Prop) (order : Prop) : test «rabbi-yannai» judge order → ¬test «rabbi-yannai» (¬judge) order := by
  unfold test at *
  by_cases h : judge <;> grind

end Talmud.PruningParity
