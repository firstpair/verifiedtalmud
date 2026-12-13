import VerifiedTalmud.Catalog

namespace Talmud.SaltedFish
open Catalog
set_option autoImplicit false

def fish (p : Person) (r d a : Prop) := p=«rav-yosef-b-chiyya» ∧ ((r → a) ∧ (d → ¬a))

theorem classification (r d a : Prop) (x : fish «rav-yosef-b-chiyya» r d a) : ¬(r ∧ d) ∧ (d → ¬a) := by
  unfold fish at *
  grind

theorem uncertainty (r d : Prop) : (fish «rav-yosef-b-chiyya» r d True ∧ fish «rav-yosef-b-chiyya» r d False) ↔ ¬r ∧ ¬d := by
  unfold fish at *
  grind

end Talmud.SaltedFish
