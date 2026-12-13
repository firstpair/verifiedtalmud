import VerifiedTalmud.Catalog

namespace Talmud.FuneralCustom
open Catalog
set_option autoImplicit false

def require (p : Person) (h w : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (h ∨ w)

theorem upgrade (h w : Prop) : (require «rabbi-yehudah-b-ilai» h w ∧ ¬w) ↔ h ∧ ¬w := by
  unfold require at *
  grind

theorem floor (h w : Prop) : (require «rabbi-yehudah-b-ilai» h w ↔ w) ↔ (h → w) := by
  unfold require at *
  grind

end Talmud.FuneralCustom
