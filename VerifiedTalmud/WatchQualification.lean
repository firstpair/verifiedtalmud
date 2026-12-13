import VerifiedTalmud.Catalog

namespace Talmud.WatchQualification
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 11:7:8–9.
MODELING: The adjacent qualification read as requiring a shared household for serving in either watch. Compare a guarantee of both options with mere access to at least one. -/

def requirement (first : Prop) (second : Prop) (clan : Prop) := (first ∨ second → clan)

def both (first : Prop) (second : Prop) := first ∧ second

theorem necessaryKinship (first : Prop) (second : Prop) (clan : Prop) : requirement first second clan → ¬clan → ¬first ∧ ¬second := by
  unfold requirement at *
  grind

theorem choiceGap (first : Prop) (second : Prop) (clan : Prop) : requirement first second clan → first ∨ second → ¬both first second → clan ∧ ¬(first ↔ second) := by
  unfold requirement both at *
  grind

end Talmud.WatchQualification
