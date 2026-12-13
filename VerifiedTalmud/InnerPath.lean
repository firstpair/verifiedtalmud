import VerifiedTalmud.Catalog

namespace Talmud.InnerPath
open Catalog
set_option autoImplicit false

def passage (o t i c : Prop) := ¬o ∧ ¬t ∧ i ∧ ¬c

theorem inner (o t i c : Prop) (x : passage o t i c) : ¬(i → c) ∧ ¬(i → o ∨ t) := by
  unfold passage at *
  grind

theorem objections (o t : Prop) : ¬passage o t True False ↔ o ∨ t := by
  unfold passage at *
  grind

end Talmud.InnerPath
