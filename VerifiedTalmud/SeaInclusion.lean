import VerifiedTalmud.Catalog

namespace Talmud.SeaInclusion
open Catalog
set_option autoImplicit false

def vow (s l d : Prop) := ((s → l) ∧ (d → s))

theorem both (s l d : Prop) (x : vow s l d) (y : d) : s ∧ l := by
  unfold vow at *
  grind

theorem asymmetric (s l : Prop) (x : l) : vow s l False ∧ (¬s → ¬vow s l True) := by
  unfold vow at *
  grind

end Talmud.SeaInclusion
