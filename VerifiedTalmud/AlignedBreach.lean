import VerifiedTalmud.Catalog

namespace Talmud.AlignedBreach
open Catalog
set_option autoImplicit false

def allow (p : Person) (m a : Prop) := p=«rav-yosef-b-chiyya» ∧ m ∨ p=«rabbah-b-nachmani» ∧ m ∧ ¬a

theorem difference (m a : Prop) : allow «rav-yosef-b-chiyya» m a ∧ ¬allow «rabbah-b-nachmani» m a ↔ m ∧ a := by
  have distinct : «rav-yosef-b-chiyya» ≠ «rabbah-b-nachmani» := by decide
  unfold allow at *
  grind

theorem sides (m a : Prop) : (allow «rabbah-b-nachmani» m a ↔ allow «rabbah-b-nachmani» m (¬a)) ↔ ¬m := by
  have distinct : «rav-yosef-b-chiyya» ≠ «rabbah-b-nachmani» := by decide
  unfold allow at *
  grind

end Talmud.AlignedBreach
