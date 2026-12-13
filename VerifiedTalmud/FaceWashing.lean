import VerifiedTalmud.Catalog

namespace Talmud.FaceWashing
open Catalog
set_option autoImplicit false

inductive Occasion where | fast | av | atonement
def channel (p : Person) (o : Occasion) (hands cloth : Bool) :=
  p = «rabbi-yehoshua-b-levi» ∧
  match o with
  | .fast => hands = false ∧ cloth = false
  | .av => hands = true ∧ cloth = false
  | .atonement => hands = false ∧ cloth = true

theorem identify (x y : Occasion) (h c : Bool)
    (a : channel «rabbi-yehoshua-b-levi» x h c)
    (b : channel «rabbi-yehoshua-b-levi» y h c) : x = y := by
  cases x <;> cases y <;> simp [channel] at * <;> grind

theorem missing_cloth (x : Occasion)
    (a : channel «rabbi-yehoshua-b-levi» x false false) :
    x ≠ .atonement ∧ x ≠ .av := by
  cases x <;> simp [channel] at *

end Talmud.FaceWashing
