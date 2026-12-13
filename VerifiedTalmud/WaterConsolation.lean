import VerifiedTalmud.Catalog

namespace Talmud.WaterConsolation
open Catalog
set_option autoImplicit false

def reassure (p : Person) (w l d : Prop) := p=«rabbi-pinchas-b-yair» ∧ ((w → ¬l) ∧ (d → ¬l))

theorem consistency (w l d : Prop) (x : reassure «rabbi-pinchas-b-yair» w l d) (h : w) : ¬l ∧ reassure «rabbi-pinchas-b-yair» w l (¬d) := by
  unfold reassure at *
  grind

theorem alternatives : reassure «rabbi-pinchas-b-yair» True False True ∧ reassure «rabbi-pinchas-b-yair» True False False ∧ ¬reassure «rabbi-pinchas-b-yair» True True False := by
  unfold reassure at *
  grind

end Talmud.WaterConsolation
