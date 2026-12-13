import VerifiedTalmud.Catalog

namespace Talmud.ReducingImpropriety
open Catalog
set_option autoImplicit false

def extension (p : Person) (j b a : Prop) := p=«rabbi-akiva» ∧ (j ∧ (j ∧ b → a))

theorem transfer (j b a : Prop) (h : extension «rabbi-akiva» j b a) (x : b) : a ∧ ¬(j ∧ ¬a) := by
  unfold extension at *
  grind

theorem needBridge (j b a : Prop) (h : extension «rabbi-akiva» j b a) (n : ¬a) : ¬b ∧ extension «rabbi-akiva» True False False := by
  unfold extension at *
  grind

end Talmud.ReducingImpropriety
