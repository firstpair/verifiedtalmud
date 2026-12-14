import VerifiedTalmud.Catalog

namespace Talmud.AddedAtBothEnds
open Catalog

/- SOURCE: Rosh Hashanah 9a:5–7.
MODELING: Use integral time ticks to model Ishmael’s derivation of a positive extension at each end. The tick size is arbitrary and does not establish a legal minimum. -/

def extended (p : Person) (start : Nat) (finish : Nat) (early : Nat) (late : Nat) := p=«rabbi-yishmael-b-elisha» ∧ early<start ∧ start≤finish ∧ finish<late

theorem totalExtension (start : Nat) (finish : Nat) (early : Nat) (late : Nat) : extended «rabbi-yishmael-b-elisha» start finish early late → finish-start+2≤late-early := by
  unfold extended at *
  grind

theorem smallestCase (start : Nat) (finish : Nat) (early : Nat) (late : Nat) : extended «rabbi-yishmael-b-elisha» start finish early late → late-early=finish-start+2 → early+1=start ∧ finish+1=late := by
  unfold extended at *
  grind

end Talmud.AddedAtBothEnds
