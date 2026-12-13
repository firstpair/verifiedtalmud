import VerifiedTalmud.Catalog

namespace Talmud.WeddingShyness
open Catalog
set_option autoImplicit false

def turning (p : Person) (t g s : Prop) := p=«rabbi-chiyya-b-abba» ∧ (t → g ∨ s)

theorem counterexample (g s : Prop) (x : turning «rabbi-chiyya-b-abba» True g s) (y : ¬g) : s ∧ ¬turning «rabbi-chiyya-b-abba» True g False := by
  unfold turning at *
  grind

theorem independent (s : Prop) : (turning «rabbi-chiyya-b-abba» True True s ∧ turning «rabbi-chiyya-b-abba» True False s) ↔ s := by
  unfold turning at *
  grind

end Talmud.WeddingShyness
