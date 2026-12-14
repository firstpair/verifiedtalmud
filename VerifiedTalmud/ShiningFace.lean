import VerifiedTalmud.Catalog

namespace Talmud.ShiningFace
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 8:1:7.
MODELING: Test the students' inference against Yohanan's alternative for Abbahu. Use two candidate explanations exhaustively for this comparison only. -/

def report (p : Person) (study : Prop) (bright : Prop) := p=«rabbi-abahu» ∧ bright ∧ study

def possibilities (treasure : Prop) (study : Prop) (bright : Prop) := bright ↔ treasure ∨ study

theorem priorInference (treasure : Prop) (study : Prop) (bright : Prop) : possibilities treasure study bright → bright → ¬study → treasure := by
  unfold possibilities at *
  grind

theorem noExclusion (study : Prop) (bright : Prop) : report «rabbi-abahu» study bright → ∀ t : Prop, possibilities t study bright := by
  unfold report possibilities at *
  grind

end Talmud.ShiningFace
