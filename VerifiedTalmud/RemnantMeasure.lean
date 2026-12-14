import VerifiedTalmud.Catalog

namespace Talmud.RemnantMeasure
open Catalog

/- SOURCE: Eruvin 80b:6–7.
MODELING: Yosei distinguishes initial food requirements from remnants. Use a positive initial threshold fixed by the group size and common indivisible accounting units. -/

def initial (amount : Nat) (minimum : Nat) := minimum≤amount

def remains (p : Person) (amount : Nat) := p=«rabbi-yose-b-chalafta» ∧ 0<amount

theorem changeInStandard (amount : Nat) (minimum : Nat) : remains «rabbi-yose-b-chalafta» amount ∧ ¬initial amount minimum ↔ 0<amount ∧ amount<minimum := by
  unfold initial remains at *
  grind

theorem depletionInterval (amount : Nat) (minimum : Nat) (used : Nat) : initial amount minimum → (remains «rabbi-yose-b-chalafta» (amount-used) ∧ ¬initial (amount-used) minimum ↔ amount-minimum<used ∧ used<amount) := by
  unfold initial remains at *
  grind

end Talmud.RemnantMeasure
