import VerifiedTalmud.Catalog

namespace Talmud.FaceDistinction
open Catalog

/- SOURCE: Avodah Zarah 42b:15–18.
MODELING: Reconstruct the argument citing Huna son of Joshua. The constellation clause must concern finding and the face clause making. Flags indicate making. -/

def faceDistinction (p : Person) (stars : Prop) (face : Prop) := p=«rav-huna-b-r-yehoshua» ∧ (¬stars ∧ face)

theorem criterion (face : Prop) : ¬faceDistinction «rav-huna-b-r-yehoshua» face face := by
  unfold faceDistinction at *
  grind

theorem consequence (stars : Prop) (face : Prop) (h : faceDistinction «rav-huna-b-r-yehoshua» stars face) (x y : Prop) (k : faceDistinction «rav-huna-b-r-yehoshua» x y) : (stars ↔ x) ∧ (face ↔ y) := by
  unfold faceDistinction at *
  grind

end Talmud.FaceDistinction
