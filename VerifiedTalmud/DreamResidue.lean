import VerifiedTalmud.Catalog

namespace Talmud.DreamResidue
open Catalog

/- SOURCE: Berakhot 55a:15–16.
MODELING: Represent Rabbi Shimon's grain and straw analogy as a positive idle component in each dream, with the remaining content not presumed true. -/

def grain (p : Person) (content : Nat) (idle : Nat) (total : Nat) := p=«shimon-bar-yochai» ∧ total=content+idle ∧ 0<idle

theorem upperBound (content : Nat) (idle : Nat) (total : Nat) : grain «shimon-bar-yochai» content idle total → content<total ∧ 1≤total := by
  unfold grain at *
  grind

theorem extremalCase (content : Nat) (idle : Nat) (total : Nat) : grain «shimon-bar-yochai» content idle total → (total=content+1 ↔ idle=1) := by
  unfold grain at *
  grind

end Talmud.DreamResidue
