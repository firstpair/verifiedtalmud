import VerifiedTalmud.Catalog

namespace Talmud.SingularTestimony
open Catalog
set_option autoImplicit false

def compatible (p : Person) (g c s a : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (g ∧ (a ↔ (g ∧ c) ∨ (¬g ∧ s)))

theorem reported (g c s : Prop) : compatible «rabbi-yehudah-b-ilai» g c s True ↔ g ∧ c := by
  unfold compatible at *
  grind

theorem unidentified (g c s : Prop) (x : compatible «rabbi-yehudah-b-ilai» g c s True) : compatible «rabbi-yehudah-b-ilai» g c (¬s) True ∧ ¬(compatible «rabbi-yehudah-b-ilai» (¬g) c s True) := by
  unfold compatible at *
  grind

end Talmud.SingularTestimony
