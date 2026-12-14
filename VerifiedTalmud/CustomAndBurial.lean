import VerifiedTalmud.Catalog

namespace Talmud.CustomAndBurial
open Catalog
set_option autoImplicit false

def explains (c m d : Prop) := ((c ∨ m) ∧ d)

theorem alternative (c d : Prop) (x : c) (y : d) : explains c True d ∧ explains c False d := by
  unfold explains at *
  grind

theorem missing (c m d : Prop) (h : explains c m d) (k : ¬c) : m ∧ d := by
  unfold explains at *
  grind

end Talmud.CustomAndBurial
