import VerifiedTalmud.Catalog

namespace Talmud.NarrowPlatform
open Catalog

/- SOURCE: Eruvin 77a:1–4.
MODELING: For the wall top apply Johanan’s distinction by whether a four-by-four square fits. Assume rectangular dimensions. The permitted resting use is not a transfer between the sides. -/

def rest (p : Person) (a b : Nat) (exchange : Prop) :=
  p=«rabbi-yochanan-b-napacha» ∧ ¬exchange ∧ ¬(4≤a ∧ 4≤b)

theorem criterion (a b : Nat) : rest «rabbi-yochanan-b-napacha» a b False ↔ min a b<4 := by
  simp [rest]; omega

theorem increase (a b d : Nat) : (rest «rabbi-yochanan-b-napacha» a b False ∧ ¬rest «rabbi-yochanan-b-napacha» (a+d) b False) ↔ a<4 ∧ 4≤a+d ∧ 4≤b := by
  unfold rest at *
  grind

end Talmud.NarrowPlatform
