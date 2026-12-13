import VerifiedTalmud.Catalog

namespace Talmud.HannahSyntax
open Catalog
set_option autoImplicit false

def shift (p : Person) (f d : Prop) := p=«hannah» ∧ (f ∧ ¬d)

theorem mark (f d : Prop) (h : shift «hannah» f d) : ¬shift «hannah» f f ∧ ¬shift «hannah» d d := by
  unfold shift at *
  grind

theorem asymmetry (f d : Prop) (h : shift «hannah» f d) : ¬shift «hannah» d f ∧ ¬(f → d) := by
  unfold shift at *
  grind

end Talmud.HannahSyntax
