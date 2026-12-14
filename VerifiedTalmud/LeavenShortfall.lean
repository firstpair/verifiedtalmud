import VerifiedTalmud.Catalog

namespace Talmud.LeavenShortfall
open Catalog

/- SOURCE: Jerusalem Talmud Orlah 2:4:4.
MODELING: Represent Jonah’s slight shortfall as a positive gap. A surplus beyond the target represents the proposed subsequent deterioration, without settling the concluding question. -/

def gap (p : Person) (needed : Nat) (initial : Nat) := p=«rabbi-yonah» ∧ initial<needed

def excess (needed : Nat) (initial : Nat) (extra : Nat) := needed<initial+extra

theorem twoPhases (needed : Nat) (initial : Nat) (extra : Nat) : gap «rabbi-yonah» needed initial → (excess needed initial extra ↔ needed-initial<extra) := by
  unfold gap excess at *
  grind

theorem improvementWithoutExcess (needed : Nat) (initial : Nat) (extra : Nat) : gap «rabbi-yonah» needed initial → extra=needed-initial → initial<initial+extra ∧ initial+extra=needed ∧ ¬excess needed initial extra := by
  unfold gap excess at *
  grind

end Talmud.LeavenShortfall
