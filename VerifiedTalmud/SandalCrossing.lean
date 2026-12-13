import VerifiedTalmud.Catalog

namespace Talmud.SandalCrossing
open Catalog

/- SOURCE: Yoma 78a:5–6.
MODELING: Reduce the exchange to Rafram's two proposals, assuming ordinary shoes fail on the reported pain and sandals are otherwise possible. The issue is Rav Ashi's initial restriction on crossing in sandals, not a ruling on every way to attend. -/

def sandal (p : Person) (water : Prop) (ruleInForce : Prop) := p=«rav-ashi» ∧ ¬(water ∧ ruleInForce)

theorem allProposalsFail (shoePain : Prop) (water : Prop) (ruleInForce : Prop) : ¬(¬shoePain ∨ sandal «rav-ashi» water ruleInForce) ↔ shoePain ∧ water ∧ ruleInForce := by
  unfold sandal at *
  grind

theorem effectOfTheRuling (shoePain : Prop) (water : Prop) : ¬((¬shoePain ∨ sandal «rav-ashi» water True) ↔ (¬shoePain ∨ sandal «rav-ashi» water False)) ↔ shoePain ∧ water := by
  unfold sandal at *
  grind

end Talmud.SandalCrossing
