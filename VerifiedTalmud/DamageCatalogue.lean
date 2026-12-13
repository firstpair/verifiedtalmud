import VerifiedTalmud.Catalog

namespace Talmud.DamageCatalogue
open Catalog

/- SOURCE: Bava Kamma 4b:12–14.
MODELING: Take Hiyya’s twenty-four categories as the union of Oshaya’s thirteen with an additional list. Use finite inclusion-exclusion. No assertion that fines explain every omitted item. -/

def unionSize (p : Person) (base extra overlap : Nat) :=
 p=«rabbi-chiyya» ∧ base+extra=24+overlap
def earlier (p : Person) (base : Nat) := p=«rabbi-oshaya» ∧ base=13

theorem disjoint (n k : Nat) (h : earlier «rabbi-oshaya» n) : unionSize «rabbi-chiyya» n 11 k ↔ k=0 := by
  unfold unionSize earlier at *
  grind

theorem lengthNeeded (n x k : Nat) (h : earlier «rabbi-oshaya» n) (g : unionSize «rabbi-chiyya» n x k) : 11≤x ∧ k=x-11 := by
  unfold unionSize earlier at *
  grind

end Talmud.DamageCatalogue
