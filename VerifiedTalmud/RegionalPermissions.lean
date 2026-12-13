import VerifiedTalmud.Catalog
/-! 1:9:1. DISPUTE rental and sale to the party in this Mishnah. Regions 0, 1, 2 denote Israel, Syria and outside. Actions in increasing order: rent house, rent field or sell house, sell field. -/
namespace Talmud.RegionalPermissions
open Catalog

def permit (view : Person) (zone level : Nat) :=
  level ≤ zone + (if view = «rabbi-yose-b-chalafta» then 1 else 0)

theorem shift (z k : Nat) : permit «rabbi-yose-b-chalafta» z k ↔ permit «rabbi-meir» (z+1) k := by
  have h : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [permit,h]

theorem exactGain (z k : Nat) : permit «rabbi-yose-b-chalafta» z k ∧ ¬ permit «rabbi-meir» z k ↔ k = z+1 := by
  have h : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [permit,h]
  omega

theorem outward (v : Person) (z w k : Nat) (le : z ≤ w) (h : permit v z k) : permit v w k :=
  Nat.le_trans h (Nat.add_le_add_right le _)

theorem lastStep : permit «rabbi-yose-b-chalafta» 2 3 ∧ ¬ permit «rabbi-meir» 2 3 := (exactGain _ _).mpr rfl

end Talmud.RegionalPermissions
