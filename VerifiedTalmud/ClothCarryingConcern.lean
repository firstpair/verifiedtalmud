import VerifiedTalmud.Catalog

namespace Talmud.ClothCarryingConcern
open Catalog

/- SOURCE: Shabbat 65a:4.
MODELING: Compare Rami bar Hama's proposed fastening condition with Rava's explanation from aversion to carrying. Treat aversion as an alternative safeguard only in the stated case. -/

def required (p : Person) (tied : Prop) := p=«rami-b-hama» ∧ tied

def alternative (p : Person) (tied : Prop) (aversion : Prop) := p=rava ∧ (tied ∨ aversion)

theorem whatRavaAdds (tied : Prop) (aversion : Prop) : alternative rava tied aversion ∧ ¬required «rami-b-hama» tied ↔ aversion ∧ ¬tied := by
  unfold required alternative at *
  grind

theorem redundantFastening (aversion : Prop) : (alternative rava False aversion ↔ alternative rava True aversion) ↔ aversion := by
  unfold alternative at *
  grind

end Talmud.ClothCarryingConcern
