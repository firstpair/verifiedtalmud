import VerifiedTalmud.Catalog

namespace Talmud.PitchHistory
open Catalog
set_option autoImplicit false

def inference (p : Person) (u a c : Prop) := p=«rabbi-akiva» ∧ ((u ∧ ¬a → c))

theorem defeater (a c : Prop) (x : inference «rabbi-akiva» True a c) (h : ¬c) : a ∧ ¬inference «rabbi-akiva» True False c := by
  unfold inference at *
  grind

theorem scope (a : Prop) : (inference «rabbi-akiva» True a True ∧ inference «rabbi-akiva» True a False) ↔ a := by
  unfold inference at *
  grind

end Talmud.PitchHistory
