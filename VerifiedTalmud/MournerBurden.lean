import VerifiedTalmud.Catalog

namespace Talmud.MournerBurden
open Catalog
set_option autoImplicit false

def bars (h c o : Prop) := (h ∨ ¬c ∨ o)

theorem divide (c o : Prop) : (bars True c o ∧ ¬bars False c o) ↔ c ∧ ¬o := by
  unfold bars at *
  grind

theorem provision (h c : Prop) (x : bars h c False) : ¬bars h True False ↔ ¬h ∧ ¬c := by
  unfold bars at *
  grind

end Talmud.MournerBurden
