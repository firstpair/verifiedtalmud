import VerifiedTalmud.Catalog

namespace Talmud.GroundConditionChallenge
open Catalog

/- SOURCE: Ketubot 39a:9.
MODELING: Analyze Zeira's counterfactual on compensation for pain only. He tests an implication, without deciding the truncated response. -/

def challenge (p : Person) (silk : Prop) (award : Prop) := p=«rav-zera» ∧ (silk → ¬award)

def broad (award : Prop) := award

theorem whenAPositiveAwardTestsThePremise (silk : Prop) (award : Prop) : broad award → (¬challenge «rav-zera» silk award ↔ silk) := by
  unfold challenge broad at *
  grind

theorem insufficiencyOfTheConverse (award : Prop) : ¬award → challenge «rav-zera» True award ∧ challenge «rav-zera» False award ∧ ¬challenge «rav-zera» True True := by
  unfold challenge at *
  grind

end Talmud.GroundConditionChallenge
