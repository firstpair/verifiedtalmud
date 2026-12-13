import VerifiedTalmud.Catalog

namespace Talmud.BathingGround
open Catalog
set_option autoImplicit false

def reply (p : Person) (d a : Prop) := p=«rabbi-yose-b-chalafta» ∧ ¬a ∧ d

theorem infer (d a : Prop) (x : reply «rabbi-yose-b-chalafta» d a) : d ∧ ¬(d → a) := by
  unfold reply at *
  grind

theorem alternative (d a : Prop) : reply «rabbi-yose-b-chalafta» d a ∨ reply «rabbi-yose-b-chalafta» (¬d) a ↔ ¬a := by
  unfold reply at *
  grind

end Talmud.BathingGround
