import VerifiedTalmud.Catalog

namespace Talmud.InclinedLanding
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 11:3:3.
MODELING: Use the transmitted outside-to-outside case only. Rested is Johanan’s additional condition, taken at the initial landing. Do not silently change the second outside to inside. -/

def outward (initial : Nat) (rolled : Nat) := initial>4 ∧ rolled>4

def qualified (p : Person) (initial : Nat) (rolled : Nat) (rested : Prop) := p=«rabbi-yochanan-b-napacha» ∧ initial>4 ∧ rolled>4 ∧ rested

theorem effectOfRolling (initial : Nat) (rolled : Nat) (rested : Prop) : outward initial rolled → ¬rested → ¬qualified «rabbi-yochanan-b-napacha» initial (rolled+1) rested := by
  unfold outward qualified at *
  grind

theorem conditionalAgreement (initial : Nat) (rolled : Nat) (rested : Prop) : initial>4 → ((outward initial rolled ↔ qualified «rabbi-yochanan-b-napacha» initial rolled rested) ↔ rested ∨ rolled≤4) := by
  unfold outward qualified at *
  grind

end Talmud.InclinedLanding
