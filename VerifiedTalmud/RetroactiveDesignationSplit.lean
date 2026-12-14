import VerifiedTalmud.Catalog

namespace Talmud.RetroactiveDesignationSplit
open Catalog
set_option autoImplicit false

def uniform (p : Person) (t r : Prop) := p=«rav-yosef-b-chiyya» ∧ (t ↔ r)

theorem conflict (t r : Prop) (x : uniform «rav-yosef-b-chiyya» t r) (h : ¬t) : ¬r ∧ ¬(uniform «rav-yosef-b-chiyya» t (¬r)) := by
  unfold uniform at *
  grind

theorem repair (t r : Prop) (x : ¬(uniform «rav-yosef-b-chiyya» t r)) : uniform «rav-yosef-b-chiyya» (¬t) r ∧ uniform «rav-yosef-b-chiyya» t (¬r) ∧ ¬(uniform «rav-yosef-b-chiyya» (¬t) (¬r)) := by
  unfold uniform at *
  grind

end Talmud.RetroactiveDesignationSplit
