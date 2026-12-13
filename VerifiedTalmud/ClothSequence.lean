import VerifiedTalmud.Catalog

namespace Talmud.ClothSequence
open Catalog
set_option autoImplicit false

def cloth (y d : Prop) := (y → d)

theorem reverse (a b : Prop) (x : cloth True a) (y : ¬cloth True b) : a ∧ ¬b ∧ cloth False b := by
  unfold cloth at *
  grind

theorem order (a b : Prop) (x : ¬(a ↔ b)) : ((cloth True a ∧ cloth False b) ↔ ¬(cloth True b ∧ cloth False a)) := by
  unfold cloth at *
  grind

end Talmud.ClothSequence
