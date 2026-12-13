import VerifiedTalmud.Catalog

namespace Talmud.ImmediateMustard
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 2:7:2.
MODELING: Consider an already made addition. Zero delay measures immediate consumption. Meir’s objection is modeled as an expectation of delay, not as a timing allowance. -/

def condition (delay : Nat) (limitMet : Prop) := limitMet ↔ delay=0

def concern (p : Person) (delay : Nat) := p=«rabbi-meir» ∧ delay>0

theorem incompatibility (delay : Nat) (limitMet : Prop) : condition delay limitMet → concern «rabbi-meir» delay → ¬limitMet := by
  unfold condition concern at *
  grind

theorem delayCorrection (delay : Nat) : concern «rabbi-meir» delay → ∀ reduction : Nat, (condition (delay-reduction) True ↔ delay≤reduction) := by
  unfold condition concern at *
  grind

end Talmud.ImmediateMustard
