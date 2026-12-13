import VerifiedTalmud.Catalog

namespace Talmud.LegClassification
open Catalog

/- SOURCE: Bekhorot 40a:12.
MODELING: Huna distinguishes location from the direction of the difference. Restrict to a single extra or missing limb. -/

def blemish (legs : Nat) := legs=3 ∨ legs=5

def additional (p : Person) (legs : Nat) (hind : Prop) := p=«rav-huna» ∧ hind ∧ (legs=3 ∨ legs=5)

theorem locationTest (legs : Nat) (hind : Prop) : blemish legs → (additional «rav-huna» legs hind ↔ hind) := by
  unfold blemish additional at *
  grind

theorem countSymmetry (legs : Nat) (hind : Prop) : additional «rav-huna» legs hind ↔ additional «rav-huna» (8-legs) hind := by
  unfold additional at *
  grind

end Talmud.LegClassification
