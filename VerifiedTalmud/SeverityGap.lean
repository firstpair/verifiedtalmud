import VerifiedTalmud.Catalog

namespace Talmud.SeverityGap
open Catalog
set_option autoImplicit false

def monotone (p : Person) (c h l : Prop) := p=«abaye» ∧ ((l → h) ∧ (h → c))

theorem independent : monotone «abaye» True True False ∧ monotone «abaye» True False False := by
  unfold monotone at *
  grind

theorem otherDirection (c h l : Prop) (x : monotone «abaye» c h l) : (l → c) ∧ (¬c → ¬l) := by
  unfold monotone at *
  grind

end Talmud.SeverityGap
