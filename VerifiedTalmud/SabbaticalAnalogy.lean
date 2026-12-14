import VerifiedTalmud.Catalog

namespace Talmud.SabbaticalAnalogy
open Catalog
set_option autoImplicit false

def distinction (w s d : Prop) := ((w ∧ ¬s → d))

theorem argument (w s d : Prop) (x : distinction w s d) (h : ¬s) (a : ¬d) : ¬w := by
  unfold distinction at *
  grind

theorem gap (s d : Prop) : (distinction True s d ∧ distinction False s d) ↔ s ∨ d := by
  unfold distinction at *
  grind

end Talmud.SabbaticalAnalogy
