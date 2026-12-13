import VerifiedTalmud.Catalog

namespace Talmud.SafeguardValue
open Catalog
set_option autoImplicit false

def allowed (p : Person) (m g : Prop) := p=«rav-yosef-b-chiyya» ∧ m ∧ ¬g

theorem split (m g : Prop) : ¬(allowed «rav-yosef-b-chiyya» m g ↔ allowed «rav-yosef-b-chiyya» m (¬g)) ↔ m := by
  unfold allowed at *
  grind

theorem recover (m g : Prop) (x : ¬allowed «rav-yosef-b-chiyya» m g) (a : m) : g ∧ allowed «rav-yosef-b-chiyya» m (¬g) := by
  unfold allowed at *
  grind

end Talmud.SafeguardValue
