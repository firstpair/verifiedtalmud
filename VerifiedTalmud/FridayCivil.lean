import VerifiedTalmud.Catalog

namespace Talmud.FridayCivil
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 4:6:4.
MODELING: Abbahu bars Friday civil proceedings and Hiyya permits them. Compare the statements within Friday, leaving the final distinction between law and practice open. -/

def blocked (p : Person) (civil : Prop) (other : Prop) :=
 (p=«rabbi-abahu» ∧ (civil ∨ other)) ∨ (p=«rabbi-chiyya» ∧ (other))

theorem contrast (civil : Prop) (other : Prop) : blocked «rabbi-abahu» civil other ∧ ¬blocked «rabbi-chiyya» civil other ↔ civil ∧ ¬other := by
  have ne : «rabbi-abahu» ≠ «rabbi-chiyya» := by decide
  unfold blocked; grind

theorem intersection (civil : Prop) (other : Prop) : blocked «rabbi-abahu» civil other ∧ blocked «rabbi-chiyya» civil other ↔ other := by
  have ne : «rabbi-abahu» ≠ «rabbi-chiyya» := by decide
  unfold blocked; grind

end Talmud.FridayCivil
