import VerifiedTalmud.Catalog

namespace Talmud.MistakenEating
open Catalog
set_option autoImplicit false

def culpability (p : Person) (m d : Prop) := p=«rabbi-akiva» ∧ (m → d)

theorem argument (m d : Prop) (x : culpability «rabbi-akiva» m d) (h : m) : d ∧ ¬culpability «rabbi-akiva» m False := by
  unfold culpability at *
  grind

theorem asymmetry (m : Prop) : (culpability «rabbi-akiva» m True ∧ culpability «rabbi-akiva» m False) ↔ ¬m := by
  unfold culpability at *
  grind

end Talmud.MistakenEating
