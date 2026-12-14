import VerifiedTalmud.Catalog

namespace Talmud.SuspicionScope
open Catalog

/- SOURCE: Bekhorot 35b:16.
MODELING: Reconstruct Pappa’s objection to combining the two rules attributed to Meir. AllMatters denotes generalized suspicion including the case tested, not an assertion about actual priests. -/

def challenge (a b : Person) (o g j t : Prop) := a=«rav-pappa» ∧ b=«rabbi-meir» ∧ (o → g) ∧ (g → ¬j ∧ ¬t)

theorem overextension (one : Prop) (allMatters : Prop) (judges : Prop) (testifies : Prop) : challenge «rav-pappa» «rabbi-meir» one allMatters judges testifies → one → ¬judges ∧ ¬testifies := by
  unfold challenge at *
  grind

theorem whichPremiseFails (one : Prop) (allMatters : Prop) (judges : Prop) (testifies : Prop) : one → judges → (allMatters → ¬judges ∧ ¬testifies) → ¬(one → allMatters) := by
  grind

end Talmud.SuspicionScope
