import VerifiedTalmud.Catalog

namespace Talmud.AudiblePrayer
open Catalog
set_option autoImplicit false

def heard (p : Person) (h f : Prop) := p=«hizkiyah-b-hiyya» ∧ (h → f)

theorem obstacle (h f : Prop) (x : heard «hizkiyah-b-hiyya» h f) (k : ¬f) : ¬h ∧ ¬heard «hizkiyah-b-hiyya» True f := by
  unfold heard at *
  grind

theorem converse (f : Prop) : (heard «hizkiyah-b-hiyya» True f ∧ heard «hizkiyah-b-hiyya» False f) ↔ f := by
  unfold heard at *
  grind

end Talmud.AudiblePrayer
