import VerifiedTalmud.Catalog

namespace Talmud.StrapSource
open Catalog
set_option autoImplicit false

def strap (p : Person) (b k : Prop) := p=«rav-yosef-b-chiyya» ∧ (b ∧ k)

theorem extra (b k : Prop) : b ∧ ¬ strap «rav-yosef-b-chiyya» b k ↔ b ∧ ¬k := by
  unfold strap at *
  grind

theorem necessary (k : Prop) : (strap «rav-yosef-b-chiyya» True k ∧ ¬ strap «rav-yosef-b-chiyya» False k) ↔ k := by
  unfold strap at *
  grind

end Talmud.StrapSource
