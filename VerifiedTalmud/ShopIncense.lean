import VerifiedTalmud.Catalog

namespace Talmud.ShopIncense
open Catalog
set_option autoImplicit false

def incense (g s b : Prop) := ((g ∧ ¬s → ¬b) ∧ (g ∧ s → b))

theorem distinguish (g s b : Prop) (x : incense g s b) (h : g) : (b ↔ s) ∧ ¬incense g (¬s) b := by
  unfold incense at *
  by_cases hs : s <;> grind

theorem scope (g s : Prop) : (incense g s False ∧ incense g s True) ↔ ¬g := by
  unfold incense at *
  grind

end Talmud.ShopIncense
