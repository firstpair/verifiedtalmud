import VerifiedTalmud.Catalog

namespace Talmud.LocalNames
open Catalog
set_option autoImplicit false

def names (j l g : Prop) := ((j ∧ l) ∨ (¬j ∧ g))

theorem paired (l g : Prop) : (names True l g ∧ names False l g) ↔ l ∧ g := by
  unfold names at *
  grind

theorem mismatch (j l g : Prop) (h : names j l g) : ¬names (¬j) l g ↔ ¬(l ↔ g) := by
  unfold names at *
  grind

end Talmud.LocalNames
