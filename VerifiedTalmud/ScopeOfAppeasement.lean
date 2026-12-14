import VerifiedTalmud.Catalog

namespace Talmud.ScopeOfAppeasement
open Catalog

/- SOURCE: Pesachim 77a:15.
MODELING: Take the affirmative exception as a single view and Yose's as the negative. Admitted means the affirmative view is included in a proposed consensus, limited that Yose is included. Food is the consensus verdict. -/

def positive (admitted : Prop) (food : Prop) := admitted → food

def negative (p : Person) (limited : Prop) (food : Prop) := p=«rabbi-yose-b-chalafta» ∧ (limited → ¬food)

theorem consensusObstruction (admitted : Prop) (limited : Prop) (food : Prop) : positive admitted food → negative «rabbi-yose-b-chalafta» limited food → ¬(admitted ∧ limited) := by
  unfold positive negative at *
  grind

theorem presumedAgreement (admitted : Prop) (limited : Prop) : limited → ((positive admitted False ∧ negative «rabbi-yose-b-chalafta» limited False) ↔ ¬admitted) := by
  unfold positive negative at *
  grind

end Talmud.ScopeOfAppeasement
