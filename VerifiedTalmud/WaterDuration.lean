import VerifiedTalmud.Catalog

namespace Talmud.WaterDuration
open Catalog
set_option autoImplicit false

def bath (s g l : Prop) := ((s ∧ g) ∨ (¬s ∧ ¬l))

theorem time (s g : Prop) : (bath s g False ∧ ¬ bath s g True) ↔ ¬s := by
  unfold bath at *
  grind

theorem quality (s l : Prop) : (bath s True l ∧ ¬ bath s False l) ↔ s := by
  unfold bath at *
  grind

end Talmud.WaterDuration
