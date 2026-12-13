import VerifiedTalmud.Catalog

namespace Talmud.PublicSignal
open Catalog
set_option autoImplicit false

def observable (p : Person) (s o : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ¬(s ↔ o)

theorem information (s o : Prop) (h : observable «rabbi-yehudah-b-ilai» s o) : (¬s → o) ∧ (¬o → s) ∧ ¬(s ∧ o) := by
  unfold observable at *
  grind

theorem loss (s o : Prop) (a : ¬s) : ¬observable «rabbi-yehudah-b-ilai» s o ↔ ¬o := by
  unfold observable at *
  grind

end Talmud.PublicSignal
