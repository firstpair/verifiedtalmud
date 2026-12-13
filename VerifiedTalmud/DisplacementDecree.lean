import VerifiedTalmud.Catalog

namespace Talmud.DisplacementDecree
open Catalog

/- SOURCE: Shabbat 83a:3.
MODELING: Test the literal opening contrast for the persons included by decree, taking movement transmission to be a consequence of full comparison. -/

def opening (direct : Prop) (movement : Prop) := direct ∧ ¬movement

def expanded (p : Person) (direct : Prop) (movement : Prop) := p=Person.akiva ∧ direct ∧ movement

def decree (movement : Prop) := movement

theorem conflictLocalized (direct : Prop) (movement : Prop) : decree movement → ((opening direct movement ∨ expanded Person.akiva direct movement) ↔ direct) := by
  unfold opening expanded decree at *
  grind

theorem onlyTheSecondCoordinateChanges (direct : Prop) (movement : Prop) : direct → (opening direct movement ↔ expanded Person.akiva direct (¬movement)) := by
  unfold opening expanded at *
  grind

end Talmud.DisplacementDecree
