import VerifiedTalmud.Catalog

namespace Talmud.TwoSharesClaim
open Catalog

/- SOURCE: Bava Batra 118a:2–3.
MODELING: Abaye allows a claim through Hepher by reversion even with no direct allotment. Test possible grounds for protest, without fixing shares. -/

def twoSharesClaim (p : Person) (direct : Prop) (returns : Prop) (hepher : Prop) := p=abaye ∧ (direct ∨ (returns ∧ hepher))

theorem criterion (direct : Prop) (returns : Prop) (hepher : Prop) : twoSharesClaim abaye direct returns hepher ∧ ¬direct ↔ ¬direct ∧ returns ∧ hepher := by
  unfold twoSharesClaim at *
  grind

theorem consequence (direct : Prop) (hepher : Prop) : twoSharesClaim abaye direct True hepher ∧ ¬twoSharesClaim abaye direct False hepher ↔ ¬direct ∧ hepher := by
  unfold twoSharesClaim at *
  grind

end Talmud.TwoSharesClaim
