import VerifiedTalmud.Catalog

namespace Talmud.EstateGuarantee
open Catalog
set_option autoImplicit false

def estate (p : Person) (w c r : Prop) := p=«rav-yosef-b-chiyya» ∧ ((w → r) ∧ (c → r))

theorem common (w c r : Prop) (x : estate «rav-yosef-b-chiyya» w c r) (h : w ∨ c) : r ∧ ¬(w ∧ ¬r) := by
  unfold estate at *
  grind

theorem independence (w c : Prop) (h : ¬w ∧ c) : (w → False) ∧ ¬estate «rav-yosef-b-chiyya» w c False ∧ estate «rav-yosef-b-chiyya» w c True := by
  unfold estate at *
  grind

end Talmud.EstateGuarantee
