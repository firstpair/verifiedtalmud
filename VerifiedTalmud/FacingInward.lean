import VerifiedTalmud.Catalog

namespace Talmud.FacingInward
open Catalog

/- SOURCE: Shevuot 16b:5–7.
MODELING: Compare the two formulations of Rava’s ruling for someone who bowed, with a fixed minimum duration for an outward bow. -/

def facingInward (p : Person) (inward : Prop) (elapsed : Nat) (needed : Nat) := p=rava ∧ (inward ∨ (¬inward ∧ needed≤elapsed))

theorem criterion (inward : Prop) (elapsed : Nat) (needed : Nat) : facingInward rava inward elapsed needed ↔ inward ∨ needed≤elapsed := by
  unfold facingInward at *
  grind

theorem consequence (elapsed : Nat) (needed : Nat) : facingInward rava True elapsed needed ∧ ¬facingInward rava False elapsed needed ↔ elapsed<needed := by
  unfold facingInward at *
  grind

end Talmud.FacingInward
