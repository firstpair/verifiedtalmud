import VerifiedTalmud.Catalog

namespace Talmud.FlaxSowing
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 2:1:11.
MODELING: Abin’s account of the same plot sown with three times as much flax as wheat. Count quarter measures and assume linear scaling across identical plots. -/

def sameArea (p : Person) (wheat : Nat) (flax : Nat) := p=«rabbi-abun-jerusalem» ∧ flax=3*wheat

theorem coverageGap (wheat : Nat) (flax : Nat) (stock : Nat) : sameArea «rabbi-abun-jerusalem» wheat flax → (wheat≤stock ∧ stock<flax ↔ wheat≤stock ∧ stock<3*wheat) := by
  unfold sameArea at *
  grind

theorem additionalStock (wheat : Nat) (flax : Nat) (stock : Nat) : sameArea «rabbi-abun-jerusalem» wheat flax → stock=wheat → flax-stock=2*stock := by
  unfold sameArea at *
  grind

end Talmud.FlaxSowing
