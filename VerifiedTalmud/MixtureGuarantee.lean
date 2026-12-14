import VerifiedTalmud.Catalog

namespace Talmud.MixtureGuarantee
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 10:1:3.
MODELING: Use Yose's numerical reasoning on the equal lots of one hundred. Bound what a draw contains without assuming random mixing. No identification of the unqualified amora with a tanna. -/

def draw (size : Nat) (ordinary : Nat) (tevel : Nat) := ordinary≤100 ∧ tevel≤100 ∧ size=ordinary+tevel

theorem sharpLowerBound (size : Nat) (ordinary : Nat) (tevel : Nat) : draw size ordinary tevel → size-100≤tevel := by
  unfold draw at *
  grind

theorem minimalGuarantee (ordinary : Nat) (tevel : Nat) : draw 100 100 0 ∧ draw 101 100 1 ∧ (draw 101 ordinary tevel → 0<tevel) := by
  unfold draw at *
  grind

end Talmud.MixtureGuarantee
