import VerifiedTalmud.Catalog

namespace Talmud.AmphoraVisibility
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 8:3:28.
MODELING: Read the visibility objection to the handle to mouth measure with the answer's hairlike exception. Visibility is an inference under test. -/

def objection (near : Prop) (seen : Prop) := near → seen

def answer (near : Prop) (tiny : Prop) (seen : Prop) := near ∧ ¬tiny → seen

theorem inferenceFromMissedDetection (near : Prop) (tiny : Prop) (seen : Prop) : answer near tiny seen → ¬seen → near → tiny := by
  unfold answer at *
  grind

theorem testingTheObjection (near : Prop) (tiny : Prop) (seen : Prop) : answer near tiny seen ∧ ¬objection near seen ↔ tiny ∧ near ∧ ¬seen := by
  unfold objection answer at *
  grind

end Talmud.AmphoraVisibility
