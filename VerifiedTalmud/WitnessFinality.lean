import VerifiedTalmud.Catalog

namespace Talmud.WitnessFinality
open Catalog
set_option autoImplicit false

def distinction (r w c : Prop) := (¬r ∧ (w → ¬c))

theorem distinguish (r w c : Prop) (x : distinction r w c) (y : w) : ¬r ∧ ¬c := by
  unfold distinction at *
  grind

theorem limit : distinction False True False ∧ distinction False False True := by
  unfold distinction at *
  grind

end Talmud.WitnessFinality
