import VerifiedTalmud.Catalog

namespace Talmud.LadderSteps
open Catalog

/- SOURCE: Eruvin 77b:9.
MODELING: Read Nahman's alternative lower and upper rung conditions as the stated routes for disconnected rungs. Use whole handbreadths. -/

def qualify (p : Person) (low : Nat) (high : Nat) (gap : Nat) := p=«rav-nachman-b-yaakov» ∧ (4≤low ∨ (low<4 ∧ 4≤high ∧ gap<3))

theorem lossAtThree (low : Nat) (high : Nat) : qualify «rav-nachman-b-yaakov» low high 2 ∧ ¬qualify «rav-nachman-b-yaakov» low high 3 ↔ low<4 ∧ 4≤high := by
  unfold qualify at *
  grind

theorem insensitiveLowerCase (low : Nat) : (∀ h g : Nat, qualify «rav-nachman-b-yaakov» low h g) ↔ 4≤low := by
  unfold qualify
  constructor
  · intro u; have a := u 0 3; grind
  · grind

end Talmud.LadderSteps
