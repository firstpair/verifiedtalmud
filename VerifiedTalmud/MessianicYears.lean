import VerifiedTalmud.Catalog

namespace Talmud.MessianicYears
open Catalog
set_option autoImplicit false

def future (p : Person) (y b : Prop) := p=«rav» ∧ (y ∧ (y → b))

theorem gap (y b : Prop) : ((y → b) ∧ ¬future «rav» y b) ↔ ¬y := by
  unfold future at *
  grind

theorem conflict (y b : Prop) (x : future «rav» y b) (h : Prop) (a : h → ¬y) : b ∧ ¬h := by
  unfold future at *
  grind

end Talmud.MessianicYears
