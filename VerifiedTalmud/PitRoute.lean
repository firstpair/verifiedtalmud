import VerifiedTalmud.Catalog

namespace Talmud.PitRoute
open Catalog
set_option autoImplicit false

def purchase (p : Person) (r b : Prop) := p=«rabbi-akiva» ∧ (b ↔ r)

theorem contrast (r b : Prop) (h : purchase «rabbi-akiva» r b) : purchase «rabbi-akiva» (¬r) (¬b) ∧ ¬purchase «rabbi-akiva» (¬r) b := by
  unfold purchase at *
  grind

theorem direction (r s b : Prop) (h : purchase «rabbi-akiva» r b) (k : purchase «rabbi-akiva» s b) : r ↔ s := by
  unfold purchase at *
  grind

end Talmud.PitRoute
