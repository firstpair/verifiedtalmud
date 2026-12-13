import VerifiedTalmud.Catalog

namespace Talmud.LeviticalSong
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 3:7:3.
MODELING: Apply Yose ben Abun’s six-reading minimum to a partition into two blocks. No upper bound is asserted. -/

def adequate (p : Person) (first : Nat) (last : Nat) := p=«rebbi-yose-b-rebbu-abun» ∧ 6≤first+last

theorem deficit (first : Nat) (last : Nat) : adequate «rebbi-yose-b-rebbu-abun» first last ↔ 6-first≤last := by
  unfold adequate at *
  grind

theorem splitBound (first : Nat) (last : Nat) : adequate «rebbi-yose-b-rebbu-abun» first last → 3≤first ∨ 3≤last := by
  unfold adequate at *
  grind

end Talmud.LeviticalSong
