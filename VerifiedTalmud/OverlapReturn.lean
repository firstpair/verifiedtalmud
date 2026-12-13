import VerifiedTalmud.Catalog

namespace Talmud.OverlapReturn
open Catalog

/- SOURCE: Eruvin 44b:10–14.
MODELING: Measure distance from the original home along one ray. Treat contact at the endpoint as sufficient for return under Shimi’s reading. Compare Abaye’s cave by asking instead about positive overlap on the roof in half-cubit ticks, not just endpoint contact. -/

def returns (p : Option Person) (dist : Nat) :=
  dist≤2000 ∨ (p=none ∧ dist-2000≤2000)
def roofOverlap (p : Person) (len : Nat) :=
  p=abaye ∧ ∃ x : Nat, x<4000 ∧ x+4000>2*len ∧ x≤2*len

theorem range (n : Nat) : (returns none n ∧ ¬returns (some «rabbah-b-nachmani») n) ↔ 2000<n ∧ n≤4000 := by
  simp [returns] <;> omega

theorem overlap (n : Nat) : roofOverlap abaye n ↔ n<4000 := by
  simp [roofOverlap]
  constructor
  · rintro ⟨x,h⟩; omega
  · intro h; exact ⟨n,by omega⟩

end Talmud.OverlapReturn
