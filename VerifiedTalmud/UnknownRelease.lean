import VerifiedTalmud.Catalog

namespace Talmud.UnknownRelease
open Catalog
set_option autoImplicit false

def response (p : Person) (a s d : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((s ↔ ¬a) ∧ (d ↔ ¬s))

theorem exclusive (a s d : Prop) (x : response «rabbi-yehudah-b-ilai» a s d) : (d ↔ a) ∧ ¬(s ∧ d) := by
  unfold response at *
  grind

theorem possible (s d : Prop) : (response «rabbi-yehudah-b-ilai» True s d ∨ response «rabbi-yehudah-b-ilai» False s d) ↔ (s ↔ ¬d) := by
  unfold response at *
  grind

end Talmud.UnknownRelease
