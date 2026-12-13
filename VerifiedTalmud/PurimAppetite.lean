import VerifiedTalmud.Catalog

namespace Talmud.PurimAppetite
open Catalog
set_option autoImplicit false

def account (p : Person) (h r : Prop) := p=«abaye» ∧ (h ∨ r)

theorem choice (h r : Prop) (h₁ : account «abaye» h r) (k : ¬h) : r ∧ ¬account «abaye» h False := by
  unfold account at *
  grind

theorem overlap (h r : Prop) (x : account «abaye» h r) : (account «abaye» (¬h) r ↔ r) := by
  unfold account at *
  grind

end Talmud.PurimAppetite
