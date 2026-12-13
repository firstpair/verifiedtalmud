import VerifiedTalmud.Catalog

namespace Talmud.LowerMixture
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 5:2:3.
MODELING: Contrast aggregation against Eleazar’s proposed inert lower component at the stated simple-majority stage only. Do not transfer to the separate hundredfold example. -/

def joined (upper : Nat) (lower : Nat) (heave : Nat) := heave<upper+lower

def inert (p : Person) (upper : Nat) (heave : Nat) := p=«rabbi-elazar-b-pedat» ∧ heave<upper

theorem separatingRange (upper : Nat) (lower : Nat) (heave : Nat) : upper≤heave → (joined upper lower heave ∧ ¬inert «rabbi-elazar-b-pedat» upper heave ↔ heave-upper<lower) := by
  unfold joined inert at *
  grind

theorem firstIncrease (upper : Nat) (lower : Nat) (heave : Nat) : ¬joined upper lower heave ∧ joined upper (lower+1) heave ↔ upper+lower=heave ∧ ¬inert «rabbi-elazar-b-pedat» upper heave := by
  unfold joined inert at *
  grind

end Talmud.LowerMixture
