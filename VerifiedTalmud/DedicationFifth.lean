import VerifiedTalmud.Catalog

namespace Talmud.DedicationFifth
open Catalog

/- SOURCE: Arakhin 28a:9–10.
MODELING: Compare a positive reserve with the fifth ceiling attributed to Eleazar ben Azaryah’s view in the English explanation of Usha’s enactment. -/

def reserve (estate : Nat) (gift : Nat) := gift<estate

def fifth (p : Person) (estate : Nat) (gift : Nat) := p=«rabbi-elazar-b-azaryah» ∧ 5*gift≤estate

theorem retainedBalance (estate : Nat) (gift : Nat) : 0<estate → fifth «rabbi-elazar-b-azaryah» estate gift → reserve estate gift ∧ 4*gift≤estate-gift := by
  unfold reserve fifth at *
  grind

theorem differenceBand (estate : Nat) (gift : Nat) : reserve estate gift → (¬fifth «rabbi-elazar-b-azaryah» estate gift ↔ estate-gift<4*gift) := by
  unfold reserve fifth at *
  grind

end Talmud.DedicationFifth
