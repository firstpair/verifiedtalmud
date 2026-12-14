import VerifiedTalmud.Catalog

namespace Talmud.VariableInterval
open Catalog
set_option autoImplicit false

def estimate (p : Person) (e t n : Nat) := p=«rav-yosef-b-chiyya» ∧ (n=e+t)

theorem variation (e t u d n : Nat) (x : estimate «rav-yosef-b-chiyya» e t n) (y : estimate «rav-yosef-b-chiyya» e u d) : (n=d ↔ t=u) ∧ (n<d ↔ t<u) := by
  unfold estimate at *
  grind

theorem localCase (e t n : Nat) (x : estimate «rav-yosef-b-chiyya» e t n) (h : 0<t) : e<n ∧ estimate «rav-yosef-b-chiyya» e 0 e ∧ ¬estimate «rav-yosef-b-chiyya» e 0 n := by
  unfold estimate at *
  grind

end Talmud.VariableInterval
