import VerifiedTalmud.Catalog

namespace Talmud.OrchardShade
open Catalog
set_option autoImplicit false

def trim (p : Person) (i b : Prop) := p=«abba-shaul» ∧ (i ∨ b)

theorem exclusion (i b : Prop) (a : i) (h : ¬b) : trim «abba-shaul» i b ∧ ¬(i → b) := by
  unfold trim at *
  grind

theorem firstClause (i b : Prop) : ¬(trim «abba-shaul» i b ↔ i) ↔ b ∧ ¬i := by
  unfold trim at *
  grind

end Talmud.OrchardShade
