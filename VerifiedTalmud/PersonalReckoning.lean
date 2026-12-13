import VerifiedTalmud.Catalog

namespace Talmud.PersonalReckoning
open Catalog

/- SOURCE: Yoma 22b:13–14.
MODELING: Test the distinction drawn between public consequence alone and personal affliction, using Rav's six-month report concerning David. -/

def report (p : Person) (months : Nat) (personal : Prop) := p=«king-david» ∧ months=6 ∧ (0<months → personal)

def publicCase (publicOnly : Prop) (personal : Prop) := publicOnly → ¬personal

theorem countingImplication (months : Nat) (publicOnly : Prop) (personal : Prop) : report «king-david» months personal → publicCase publicOnly personal → ¬publicOnly := by
  unfold report publicCase at *
  grind

theorem underlyingDistinction (months : Nat) (publicOnly : Prop) (personal : Prop) : publicCase publicOnly personal → publicOnly → (0<months → personal) → months=0 := by
  unfold publicCase at *
  grind

end Talmud.PersonalReckoning
