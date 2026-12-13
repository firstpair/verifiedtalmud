import VerifiedTalmud.Catalog

namespace Talmud.BeamAmbiguity
open Catalog

/- SOURCE: Eruvin 11b:27.
MODELING: Treat Eliezer’s two side posts as a minimum and leave the beam question open. Compare satisfaction of the two possible structural requirements. -/

def bare (p : Person) (posts : Nat) := p=Person.eliezer ∧ 2≤posts

def added (p : Person) (posts : Nat) (beam : Prop) := p=Person.eliezer ∧ 2≤posts ∧ beam

theorem discriminatingConstruction (posts : Nat) (beam : Prop) : ¬(bare Person.eliezer posts ↔ added Person.eliezer posts beam) ↔ 2≤posts ∧ ¬beam := by
  unfold bare added at *
  grind

theorem whenAddingAPostHelps (posts : Nat) (beam : Prop) : ¬(bare Person.eliezer posts ∧ added Person.eliezer posts beam) ∧ bare Person.eliezer (posts+1) ∧ added Person.eliezer (posts+1) beam ↔ posts=1 ∧ beam := by
  unfold bare added at *
  grind

end Talmud.BeamAmbiguity
