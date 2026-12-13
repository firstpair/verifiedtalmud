import VerifiedTalmud.Catalog

namespace Talmud.AnahGenerationPuzzle
open Catalog

/- SOURCE: Pesachim 54a:15.
MODELING: Test reading the two lists as assigning adjacent generation numbers to every father and son. This is the naive reading under pressure rather than a historical genealogy. -/

def first (seir : Nat) (zibeon : Nat) (anah : Nat) := zibeon=seir+1 ∧ anah=seir+1

def second (zibeon : Nat) (anah : Nat) := anah=zibeon+1

theorem conflictOfLists (seir : Nat) (zibeon : Nat) (anah : Nat) : first seir zibeon anah → ¬second zibeon anah := by
  unfold first second at *
  grind

theorem whichEntryMustMove (seir : Nat) (zibeon : Nat) (anah : Nat) : zibeon=seir+1 → second zibeon anah → anah=seir+2 ∧ ¬first seir zibeon anah := by
  unfold first second at *
  grind

end Talmud.AnahGenerationPuzzle
