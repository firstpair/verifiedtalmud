import VerifiedTalmud.Catalog

namespace Talmud.OpposingInferences
open Catalog
set_option autoImplicit false

def transfer (h c : Prop) := ((c → h) ∧ (¬h → ¬c))

theorem paired (h c : Prop) : transfer h c ↔ ¬(c ∧ ¬h) := by
  unfold transfer at *
  grind

theorem possibility (h c : Prop) (x : transfer h c) (y : ¬(h ↔ c)) : h ∧ ¬c := by
  unfold transfer at *
  grind

end Talmud.OpposingInferences
