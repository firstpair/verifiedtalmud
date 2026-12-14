import VerifiedTalmud.Catalog

namespace Talmud.PalacePearlEvidence
open Catalog
set_option autoImplicit false

def identify (p : Person) (s r w : Prop) := p=«rabbi-pinchas-b-yair» ∧ ((w → r) ∧ (r → ¬s))

theorem confirmation (s r w : Prop) (a : identify «rabbi-pinchas-b-yair» s r w) (b : w) : r ∧ ¬s := by
  unfold identify at *
  grind

theorem limit : identify «rabbi-pinchas-b-yair» True False False ∧ identify «rabbi-pinchas-b-yair» False True False := by
  unfold identify at *
  grind

end Talmud.PalacePearlEvidence
