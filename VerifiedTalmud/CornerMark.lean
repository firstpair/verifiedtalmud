import VerifiedTalmud.Catalog

namespace Talmud.CornerMark
open Catalog

/- SOURCE: Sanhedrin 87b:15–16.
MODELING: Use the corner requirements under the opening attribution to Eleazar son of Simeon. The embedded quotation varies אלעזר and אליעזר. Count complete bean units. -/

def sizeOK (length : Nat) (width : Nat) := length≥2 ∧ width≥1

def fullTest (p : Person) (length : Nat) (width : Nat) (stones : Nat) (walls : Nat) (corner : Prop) := p=«rabbi-elazar-b-shimon» ∧ length≥2 ∧ width≥1 ∧ stones≥2 ∧ walls≥2 ∧ corner

theorem spatialDefect (length : Nat) (width : Nat) (stones : Nat) (walls : Nat) (corner : Prop) : sizeOK length width → (¬fullTest «rabbi-elazar-b-shimon» length width stones walls corner ↔ ¬corner ∨ stones<2 ∨ walls<2) := by
  unfold sizeOK fullTest at *
  grind

theorem noDimensionalCure (length : Nat) (width stones walls extra : Nat) (corner : Prop) : walls=1 → ¬fullTest «rabbi-elazar-b-shimon» (length+extra) (width+extra) stones walls corner := by
  unfold fullTest at *
  grind

end Talmud.CornerMark
