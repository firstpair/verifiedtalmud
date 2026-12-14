import VerifiedTalmud.Catalog

namespace Talmud.CloakAcquisitionPath
open Catalog
set_option autoImplicit false

def explanation (p : Person) (a c h l : Prop) := p=«rava» ∧ ((a → h) ∧ (h → l) ∧ ¬c)

theorem transfer (a c h l : Prop) (x : explanation «rava» a c h l) (k : a) : l ∧ ¬(l → c) := by
  unfold explanation at *
  grind

theorem gap (a c h l : Prop) (x : explanation «rava» a c h l) (k : ¬l) : ¬h ∧ ¬a ∧ explanation «rava» False False False True := by
  unfold explanation at *
  grind

end Talmud.CloakAcquisitionPath
