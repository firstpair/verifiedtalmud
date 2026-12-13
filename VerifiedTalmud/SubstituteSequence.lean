import VerifiedTalmud.Catalog

namespace Talmud.SubstituteSequence
open Catalog
set_option autoImplicit false

def eligible (p : Person) (v : Prop) (f s t : Nat) := p=«rava» ∧ s<t ∧ (v ∨ s<f)

theorem different (f s t : Nat) (h : f≠s) : eligible «rava» True f s t ∧ ¬eligible «rava» False f s t ↔ f<s ∧ s<t := by
  unfold eligible at *
  grind

theorem same (f s t : Nat) (h : f≤t) (x : s<f) : eligible «rava» True f s t ∧ eligible «rava» False f s t := by
  unfold eligible at *
  grind

end Talmud.SubstituteSequence
