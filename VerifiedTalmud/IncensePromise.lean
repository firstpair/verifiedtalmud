import VerifiedTalmud.Catalog

namespace Talmud.IncensePromise
open Catalog
set_option autoImplicit false

def needed (s f h : Prop) := (s ∨ (f ∧ ¬h))

theorem difference (f h : Prop) : (needed True f h ∧ ¬ needed False f h) ↔ ¬f ∨ h := by
  unfold needed at *
  grind

theorem common (f h : Prop) : (needed True f h ∧ needed False f h) ↔ f ∧ ¬h := by
  unfold needed at *
  grind

end Talmud.IncensePromise
