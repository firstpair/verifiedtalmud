import VerifiedTalmud.Catalog

namespace Talmud.RinseCompletion
open Catalog
set_option autoImplicit false

def rinse (p : Person) (r c a : Prop) := p=«rav-yosef-b-chiyya» ∧ ((r → c) ∧ (c → a))

theorem complete (r c a : Prop) (h : rinse «rav-yosef-b-chiyya» r c a) : (r → a) ∧ (¬a → ¬r ∧ ¬c) := by
  unfold rinse at *
  grind

theorem ordinary (r a : Prop) : (rinse «rav-yosef-b-chiyya» r False a ∧ ¬a) ↔ ¬r ∧ ¬a := by
  unfold rinse at *
  grind

end Talmud.RinseCompletion
