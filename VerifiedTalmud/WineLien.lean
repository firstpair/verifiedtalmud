import VerifiedTalmud.Catalog

namespace Talmud.WineLien
open Catalog
set_option autoImplicit false

def security (l w r : Prop) := ((l → w) ∧ (w → ¬r))

theorem release (l w r : Prop) (x : security l w r) (h : r) : ¬l ∧ ¬w := by
  unfold security at *
  grind

theorem debtOnly : security False False True ∧ security True True False := by
  unfold security at *
  grind

end Talmud.WineLien
