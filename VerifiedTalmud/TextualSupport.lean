import VerifiedTalmud.Catalog

namespace Talmud.TextualSupport
open Catalog
set_option autoImplicit false

def challenge (p : Person) (d r : Prop) := p=«abaye» ∧ (d → ¬r)

theorem objection (d r : Prop) (x : challenge «abaye» d r) (v : r) : ¬d ∧ ¬challenge «abaye» True r := by
  unfold challenge at *
  grind

theorem support (d r : Prop) (x : challenge «abaye» d r) (s : Prop) (h : r ∧ s) : s ∧ ¬d ∧ ¬(s → d) := by
  unfold challenge at *
  grind

end Talmud.TextualSupport
