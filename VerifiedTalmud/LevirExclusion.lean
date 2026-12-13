import VerifiedTalmud.Catalog

namespace Talmud.LevirExclusion
open Catalog
set_option autoImplicit false

def scope (p : Person) (b l : Prop) := p=«rav-ashi» ∧ ((b → l) ∧ ¬l)

theorem exclude (b l : Prop) (x : scope «rav-ashi» b l) : ¬b ∧ ¬(b ∨ l) := by
  unfold scope at *
  grind

theorem independent (f : Prop) : scope «rav-ashi» False False ∧ ((f → False) ↔ ¬f) ∧ ¬scope «rav-ashi» True f := by
  unfold scope at *
  grind

end Talmud.LevirExclusion
