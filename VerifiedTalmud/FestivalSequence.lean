import VerifiedTalmud.Catalog

namespace Talmud.FestivalSequence
open Catalog

/- SOURCE: Beitzah 19b:8–10.
MODELING: Abaye distinguishes delay from permission. The prefix before Passover consists of zero to two festivals. Count completed festivals in the ordinary cycle. -/

def delayed (p : Person) (skip passed : Nat) := p=«shimon-bar-yochai» ∧ skip+3 ≤ passed

theorem gap (s n : Nat) (h : s≤2) (a : 3≤n) (b : ¬delayed «shimon-bar-yochai» s n) : n=3 ∨ n=4 := by
  unfold delayed at *
  grind

theorem four (s : Nat) (h : s≤2) : ¬delayed «shimon-bar-yochai» s 4 ↔ s=2 := by
  unfold delayed at *
  grind

end Talmud.FestivalSequence
