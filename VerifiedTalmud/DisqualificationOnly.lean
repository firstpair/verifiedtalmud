import VerifiedTalmud.Catalog

namespace Talmud.DisqualificationOnly
open Catalog
set_option autoImplicit false

def test (i d : Prop) := (i → d)

theorem different (i d : Prop) (x : test i d) (k : ¬(i ↔ d)) : d ∧ ¬i := by
  unfold test at *
  grind

theorem insufficient (d : Prop) : (test False d ∧ test True d) ↔ d := by
  unfold test at *
  grind

end Talmud.DisqualificationOnly
