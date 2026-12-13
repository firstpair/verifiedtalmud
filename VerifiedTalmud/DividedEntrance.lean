import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 60a:6-7. Rami bar Ḥama tests courtyard allocation. Rava raises privacy even when allocation does not increase.
MODEL: One door of width twice w becomes two of width w. The comparison uses four cubits as the minimal frontage per door.
-/
namespace Talmud.DividedEntrance
open Catalog

def frontage (v : Person) (w : Nat) :=
  v=«rami-b-hama» ∧ 2*max 4 w ≤ max 4 (2*w)

def objection (v : Person) (doors : Nat) :=
  v=«rava» ∧ 1<doors

theorem boundary (w : Nat) :
    frontage «rami-b-hama» w ∧ objection «rava» 2 ↔ 4≤w := by
  simp [frontage,objection]; omega

theorem minimum (w : Nat) (h : frontage «rami-b-hama» w) :
    8≤2*w ∧ 2*max 4 w=max 4 (2*w) := by
  simp [frontage] at h; omega

end Talmud.DividedEntrance
