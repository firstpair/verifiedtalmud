import VerifiedTalmud.Catalog

namespace Talmud.WitnessInterests
open Catalog
set_option autoImplicit false

def payments (p : Person) (i j m : Nat) := p=«rav-yosef-b-chiyya» ∧ (i≠j ∧ 0<m)

theorem same (i m : Nat) : ¬payments «rav-yosef-b-chiyya» i i m ∧ ¬payments «rav-yosef-b-chiyya» (i+1) i 0 := by
  unfold payments at *
  grind

theorem relabel (i j m k : Nat) (x : payments «rav-yosef-b-chiyya» i j m) : payments «rav-yosef-b-chiyya» (i+k) (j+k) m ∧ ¬payments «rav-yosef-b-chiyya» i i m := by
  unfold payments at *
  grind

end Talmud.WitnessInterests
