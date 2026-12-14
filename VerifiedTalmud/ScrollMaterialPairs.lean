import VerifiedTalmud.Catalog

namespace Talmud.ScrollMaterialPairs
open Catalog
set_option autoImplicit false

def eligible (a b c d : Prop) := ((a ↔ b) ∧ c ∧ d)

theorem extend (a b c d e : Prop) (x : eligible a b c d) (y : eligible b e d True) : eligible a e c True := by
  unfold eligible at *
  grind

theorem exclude (a b c d : Prop) (x : eligible a b c d) : ¬eligible a (¬b) c d ∧ ¬eligible a b c False := by
  unfold eligible at *
  grind

end Talmud.ScrollMaterialPairs
