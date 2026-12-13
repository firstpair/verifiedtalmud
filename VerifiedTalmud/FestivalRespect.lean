import VerifiedTalmud.Catalog

namespace Talmud.FestivalRespect
open Catalog
set_option autoImplicit false

def basis (p : Person) (b l s : Prop) := p=«rav-yosef-b-chiyya» ∧ ((b → l ∧ s) ∧ s)

theorem independent (b l s : Prop) (h : basis «rav-yosef-b-chiyya» b l s) (k : ¬l) : s ∧ ¬b := by
  unfold basis at *
  grind

theorem common (b l s : Prop) (h : basis «rav-yosef-b-chiyya» b l s) (x : b) : l ∧ s ∧ basis «rav-yosef-b-chiyya» False False s := by
  unfold basis at *
  grind

end Talmud.FestivalRespect
