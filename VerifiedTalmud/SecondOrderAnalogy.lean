import VerifiedTalmud.Catalog

namespace Talmud.SecondOrderAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 1:2:2.
MODELING: Compare the argument through the female case for documentary acquisition with an alternative independent source. Count only derivations using these routes. Rabbi Akiva permits inference from an inference while Rabbi Yishmael does not on the distinction posed. -/

def chained (p : Person) (firstStep : Prop) (transfer : Prop) (otherSource : Prop) := p=Person.akiva ∧ (otherSource ∨ firstStep ∧ transfer)

def direct (p : Person) (otherSource : Prop) := p=«rabbi-yishmael-b-elisha» ∧ otherSource

theorem dependenceOnChain (firstStep : Prop) (transfer : Prop) (otherSource : Prop) : chained Person.akiva firstStep transfer otherSource ∧ ¬direct «rabbi-yishmael-b-elisha» otherSource ↔ firstStep ∧ transfer ∧ ¬otherSource := by
  unfold chained direct at *
  grind

theorem reversalImpossible (firstStep : Prop) (transfer : Prop) (otherSource : Prop) : (direct «rabbi-yishmael-b-elisha» otherSource → chained Person.akiva firstStep transfer otherSource) ∧ (¬direct «rabbi-yishmael-b-elisha» otherSource ∧ ¬chained Person.akiva firstStep transfer otherSource ↔ ¬otherSource ∧ (¬firstStep ∨ ¬transfer)) := by
  unfold chained direct at *
  grind

end Talmud.SecondOrderAnalogy
