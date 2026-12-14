import VerifiedTalmud.Catalog

namespace Talmud.ReleasedBirdInterpretation
open Catalog

/- SOURCE: Kiddushin 57a:14–15.
MODELING: Take true as prohibited. Treat the two rival assignments as exhaustive and Yohanan's report of Shimon's living creature premise as under challenge. -/

def pair (released : Prop) (other : Prop) := ¬(released ↔ other)

def premise (p : Person) (released : Prop) := p=«shimon-bar-yochai» ∧ ¬released

theorem selectingAReading (released : Prop) (other : Prop) : pair released other → premise «shimon-bar-yochai» released → other := by
  unfold pair premise at *
  grind

theorem effectOfWithdrawingThePremise (released : Prop) (other : Prop) : pair released other → pair other released ∧ ¬(premise «shimon-bar-yochai» released ↔ premise «shimon-bar-yochai» other) := by
  unfold pair premise at *
  grind

end Talmud.ReleasedBirdInterpretation
