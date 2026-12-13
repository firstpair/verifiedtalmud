import VerifiedTalmud.Catalog

namespace Talmud.TownRadius
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 5:7:1.
MODELING: Measure outward along a fixed ray from the eruv. The town extends d cubits along that ray. Exclude other boundaries, turns and intervening towns. -/

def fits (p : Option Person) (d n : Nat) := n≤2000 ∨ (p=none ∧ n≤d+2000)

theorem gap (d n : Nat) :
    (fits none d n ∧ ¬fits (some Person.akiva) d n) ↔ 2000<n ∧ n≤2000+d := by
  simp [fits]
  omega

theorem coincidence (d : Nat) :
    (∀ n, fits none d n ↔ fits (some Person.akiva) d n) ↔ d=0 := by
  simp [fits]
  constructor
  · intro h
    specialize h (d+2000)
    omega
  · intro h n
    omega

theorem interior (d : Nat) :
    (∀ n, n≤d → fits (some Person.akiva) d n) ↔ d≤2000 := by
  simp [fits]
  constructor
  · intro h
    exact h d (by omega)
  · intro h n e
    omega

end Talmud.TownRadius
