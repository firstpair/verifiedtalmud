import VerifiedTalmud.Catalog

namespace Talmud.MistakenAnnulment
open Catalog
set_option autoImplicit false

def redo (w k o : Prop) := (¬w ∨ ¬k ∨ ¬o)

theorem correct (k o : Prop) : (redo False k o ∧ ¬redo True k o) ↔ k ∧ o := by
  unfold redo at *
  grind

theorem other (w k o : Prop) (x : redo w k o) (y : w) : redo w o k ∧ ¬(k ∧ o) := by
  unfold redo at *
  grind

end Talmud.MistakenAnnulment
