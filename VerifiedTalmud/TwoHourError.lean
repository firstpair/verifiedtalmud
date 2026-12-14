import VerifiedTalmud.Catalog

namespace Talmud.TwoHourError
open Catalog

/- SOURCE: Pesachim 12b:6.
MODELING: Rava's account of Meir in common ticks. Compare the strict error bound with the sun-direction objection. -/

def bound (p : Person) (hour : Nat) (gap : Nat) := p=rava ∧ gap<2*hour

def possible (hour : Nat) (gap : Nat) (opposite : Prop) := gap<2*hour ∧ ¬opposite

theorem defeatingAnEstimate (hour : Nat) (gap : Nat) (opposite : Prop) : bound rava hour gap → (¬possible hour gap opposite ↔ opposite) := by
  unfold bound possible at *
  grind

theorem oneTickMargin (hour : Nat) : 0<hour → bound rava hour (2*hour-1) ∧ ¬possible hour (2*hour-1) True := by
  unfold bound possible at *
  grind

end Talmud.TwoHourError
