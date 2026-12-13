import VerifiedTalmud.Catalog

namespace Talmud.CompelledExtension
open Catalog
set_option autoImplicit false

def permission (s d : Prop) := (¬s ∨ d)

theorem difference (d : Prop) : (permission False d ∧ ¬permission True d) ↔ ¬d := by
  unfold permission at *
  grind

theorem recovery (s : Prop) (h : permission s False) : ¬s ∧ permission s True := by
  unfold permission at *
  grind

end Talmud.CompelledExtension
