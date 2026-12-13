import VerifiedTalmud.Catalog

namespace Talmud.GiftPowers
open Catalog
set_option autoImplicit false

def gift (p : Person) (r l : Prop) := p=«rav» ∧ (¬r ∧ l)

theorem ordinary (v : Prop) : ¬gift «rav» v v ∧ gift «rav» False True := by
  unfold gift at *
  grind

theorem changes (r l : Prop) (x : gift «rav» r l) : ¬gift «rav» (¬r) l ∧ ¬gift «rav» r (¬l) := by
  unfold gift at *
  grind

end Talmud.GiftPowers
