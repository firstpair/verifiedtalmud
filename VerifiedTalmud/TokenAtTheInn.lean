import VerifiedTalmud.Catalog

namespace Talmud.TokenAtTheInn
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 6:3:5.
MODELING: Compare Yohanan's land price minimum with Jacob bar Aha's walnut or date example. Use a fine unit in which one peruta is the given minimum. Do not assume the actual token's value. -/

def land (p : Person) (value : Nat) (minimum : Nat) := p=«rabbi-yochanan-b-napacha» ∧ minimum≤value

def rental (p : Person) (value : Nat) (minimum : Nat) (token : Prop) := p=«rabbi-yaakov-b-acha» ∧ (token ∨ minimum≤value)

theorem counterexampleRequired (value : Nat) (minimum : Nat) (token : Prop) : rental «rabbi-yaakov-b-acha» value minimum token ∧ ¬land «rabbi-yochanan-b-napacha» value minimum ↔ token ∧ value<minimum := by
  unfold land rental at *
  grind

theorem equalOutcomesAboveMinimum (value : Nat) (minimum : Nat) : (rental «rabbi-yaakov-b-acha» value minimum True ↔ land «rabbi-yochanan-b-napacha» value minimum) ↔ minimum≤value := by
  unfold land rental at *
  grind

end Talmud.TokenAtTheInn
