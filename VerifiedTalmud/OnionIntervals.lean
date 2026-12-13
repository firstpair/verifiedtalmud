import VerifiedTalmud.Catalog

namespace Talmud.OnionIntervals
open Catalog
set_option autoImplicit false

/- Repeat the pattern with a two-row onion strip between cleared
   pairs, omitting any extra strip beyond the final pair. -/
def planted (p : Person) (blocks : Nat) :=
  if p = «rabbi-akiva» then 2*blocks else if p = «rabbi-yishmael-b-elisha» then blocks else 0

def footprint (blocks : Nat) := 2*blocks + 2*(blocks-1)

theorem capacity (rows blocks : Nat) (h : 0 < blocks) :
    footprint blocks ≤ rows ↔ blocks ≤ (rows+2)/4 := by
  unfold footprint
  omega

theorem yield_gap (n : Nat) :
    planted «rabbi-akiva» n - planted «rabbi-yishmael-b-elisha» n = n := by
  have h : «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» := by decide
  simp [planted,h]
  omega

theorem two_blocks :
    footprint 2 = 6 ∧ planted «rabbi-akiva» 2 = 4 ∧ planted «rabbi-yishmael-b-elisha» 2 = 2 := by
  have h : «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» := by decide
  simp [planted,footprint,h]

end Talmud.OnionIntervals
