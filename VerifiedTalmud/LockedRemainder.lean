import VerifiedTalmud.Catalog

namespace Talmud.LockedRemainder
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 4:2:2.
MODELING: Yose excludes suspended liability for resolvable doubt. Key means access can be recovered, not that the key is presently in hand. -/

def exclusion (doubtful : Prop) (key : Prop) (liable : Prop) := doubtful ∧ key → ¬liable

def ordinary (doubtful : Prop) (liable : Prop) := liable → doubtful

theorem unresolvedNecessity (doubtful : Prop) (key : Prop) (liable : Prop) : exclusion doubtful key liable → ordinary doubtful liable → liable → ¬key := by
  unfold exclusion ordinary at *
  grind

theorem sufficiencyGap (doubtful : Prop) (key : Prop) : (exclusion doubtful key True ∧ ordinary doubtful True ↔ doubtful ∧ ¬key) ∧ exclusion doubtful key False ∧ ordinary doubtful False := by
  unfold exclusion ordinary at *
  grind

end Talmud.LockedRemainder
