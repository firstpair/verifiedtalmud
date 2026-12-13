import VerifiedTalmud.Catalog

namespace Talmud.NamedLocation
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 6:3:2.
MODELING: Use the common reading of a statement of whereabouts as guidance only, distinct from an explicit restriction. Model the location objection alone, leaving the difficult opening negation and other validity questions aside. -/

def guidance (indication : Prop) (exclusive : Prop) := indication → ¬exclusive

def bar (exclusive : Prop) (elsewhere : Prop) (objection : Prop) := objection ↔ exclusive ∧ elsewhere

theorem elsewhereIsInsufficient (indication : Prop) (exclusive : Prop) (elsewhere : Prop) (objection : Prop) : guidance indication exclusive → bar exclusive elsewhere objection → indication → elsewhere → ¬objection := by
  unfold guidance bar at *
  grind

theorem recoveringTheRestriction (indication : Prop) (exclusive : Prop) (elsewhere : Prop) (objection : Prop) : guidance indication exclusive → bar exclusive elsewhere objection → elsewhere → (objection ↔ exclusive ∧ ¬indication) := by
  unfold guidance bar at *
  grind

end Talmud.NamedLocation
