import VerifiedTalmud.Catalog

namespace Talmud.MournerQuorum
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 4:4:5.
MODELING: Distinguish mourners of the same death from mourners of another death following Abuna's proposed reconciliation. Keep the required quorum arbitrary. -/

def eligible (ordinary : Nat) (other : Nat) (target : Nat) := target≤ordinary+other

def allPresent (ordinary : Nat) (same : Nat) (other : Nat) (target : Nat) := target≤ordinary+other+same

theorem apparentQuorum (ordinary : Nat) (same : Nat) (other : Nat) (target : Nat) : allPresent ordinary same other target ∧ ¬eligible ordinary other target ↔ ordinary+other<target ∧ target-(ordinary+other)≤same := by
  unfold eligible allPresent at *
  grind

theorem reclassification (ordinary : Nat) (other : Nat) (target : Nat) : ¬eligible ordinary other target ∧ eligible ordinary (other+1) target ↔ ordinary+other+1=target := by
  unfold eligible at *
  grind

end Talmud.MournerQuorum
