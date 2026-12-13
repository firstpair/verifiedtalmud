import VerifiedTalmud.Catalog

namespace Talmud.BetrothalMeal
open Catalog

/- SOURCE: Jerusalem Talmud Beitzah 5:2:12.
MODELING: Apply the distinction between the betrothal and its feast in the reported Friday restriction. Compare the initial literal scope with the explanation. -/

def literal (friday : Prop) (betrothal : Prop) := friday ∧ betrothal

def qualified (friday : Prop) (feast : Prop) := friday ∧ feast

theorem unaccompaniedBetrothal (friday : Prop) (betrothal : Prop) (feast : Prop) : literal friday betrothal ∧ ¬qualified friday feast ↔ friday ∧ betrothal ∧ ¬feast := by
  unfold literal qualified at *
  grind

theorem bundledEvents (friday : Prop) (betrothal : Prop) (feast : Prop) : (friday ∧ betrothal → feast) → (literal friday betrothal → qualified friday feast) := by
  unfold literal qualified at *
  grind

end Talmud.BetrothalMeal
