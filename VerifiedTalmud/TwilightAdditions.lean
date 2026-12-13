import VerifiedTalmud.Catalog

namespace Talmud.TwilightAdditions
open Catalog
set_option autoImplicit false

def extension (p : Person) (a d : Prop) (n : Nat) := p=«aaron» ∧ ((a ∧ d ∧ n=12) ∨ (¬a ∧ ¬d ∧ n=10) ∨ (¬(a ↔ d) ∧ n=11))

theorem ambiguous (a d : Prop) : extension «aaron» a d 11 ↔ ¬(a ↔ d) := by
  unfold extension at *
  grind

theorem oneMore (d : Prop) (n : Nat) (h : extension «aaron» False d n) : extension «aaron» True d (n+1) ∧ ¬ extension «aaron» True d n := by
  unfold extension at *
  grind

end Talmud.TwilightAdditions
