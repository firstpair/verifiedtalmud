import VerifiedTalmud.Catalog

namespace Talmud.RepudiationDeath
open Catalog
set_option autoImplicit false

def caseFit (p : Person) (r d f : Prop) := p=«rebbi-abba-mari» ∧ (¬r ∧ (d ∨ f))

theorem alive (r f : Prop) : caseFit «rebbi-abba-mari» r False f ↔ ¬r ∧ f := by
  unfold caseFit at *
  grind

theorem necessary (r d f : Prop) (x : caseFit «rebbi-abba-mari» r d f) (h : ¬f) : d ∧ ¬r ∧ ¬caseFit «rebbi-abba-mari» r False f := by
  unfold caseFit at *
  grind

end Talmud.RepudiationDeath
