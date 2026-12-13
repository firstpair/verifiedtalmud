import VerifiedTalmud.Catalog

namespace Talmud.OliveCuttings
open Catalog

/- SOURCE: Bava Kamma 81a:9.
MODELING: Tanhum and Berayes transmit an elder’s qualification. Use one egg-sized unit on a common integral scale for the olive remainder. Other plants use different criteria and are outside this calculation. -/

def allowed (reporter : Person) (egg original removed : Nat) :=
  (reporter=«rabbi-berayes» ∨ reporter=«rabbi-tanchum») ∧ egg≤original-removed

theorem limit (s n r : Nat) (hs : 0<s) :
    allowed «rabbi-berayes» s n r ↔ s+r≤n := by
  simp [allowed]
  omega

theorem cumulative (s n a b : Nat) (hs : 0<s) :
    (allowed «rabbi-tanchum» s n a ∧ allowed «rabbi-berayes» s (n-a) b) ↔
    allowed «rabbi-berayes» s n (a+b) := by
  simp [allowed]
  omega

theorem maximal (s n r : Nat) (hs : 0<s) :
    (allowed «rabbi-berayes» s n r ∧ ¬allowed «rabbi-berayes» s n (r+1)) ↔ n=s+r := by
  rw [limit _ _ _ hs,limit _ _ _ hs]
  omega

end Talmud.OliveCuttings
