import VerifiedTalmud.Catalog

namespace Talmud.BinaryBetrothal
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 2:1:4.
MODELING: Express Shimon’s two alternative effects of maamar as a full positive number of units or zero. -/

def possible (p : Person) (full x : Nat) := p=«shimon-bar-yochai» ∧ (x=0 ∨ x=full)

theorem half (f x : Nat) (h : f>0) (k : 2*x=f) : ¬possible «shimon-bar-yochai» f x := by
  unfold possible at *
  grind

theorem residue (f x : Nat) (h : possible «shimon-bar-yochai» f x) : (x>0 → f-x=0) ∧ possible «shimon-bar-yochai» f (f-x) := by
  unfold possible at *
  grind

end Talmud.BinaryBetrothal
