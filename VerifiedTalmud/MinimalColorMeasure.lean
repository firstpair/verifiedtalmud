import VerifiedTalmud.Catalog

namespace Talmud.MinimalColorMeasure
open Catalog

/- SOURCE: Chullin 56b:3.
MODELING: Rabbi Yohanan's transmission compares the two minimum measures, each triggered by any positive quantity. Use independent nonnegative counts. -/

def color (p : Person) (green : Nat) := p=«rabbi-yochanan-b-napacha» ∧ 0<green

def other (perforation : Nat) := 0<perforation

theorem onlyZeroSeparates (green : Nat) (perforation : Nat) : ¬(color «rabbi-yochanan-b-napacha» green ↔ other perforation) ↔ green=0 ∧ 0<perforation ∨ perforation=0 ∧ 0<green := by
  unfold color other at *
  grind

theorem comparativeImplication (green : Nat) (perforation : Nat) : green≤perforation → color «rabbi-yochanan-b-napacha» green → other perforation := by
  unfold color other at *
  grind

end Talmud.MinimalColorMeasure
