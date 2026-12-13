import VerifiedTalmud.Catalog

namespace Talmud.MixedQabs
open Catalog
set_option autoImplicit false

def mixed (p : Person) (a b t : Nat) := p=«rav-zera» ∧ (a<t ∧ b<t ∧ t≤a+b)

theorem difference (a b t : Nat) (h : mixed «rav-zera» a b t) : 0<a ∧ 0<b ∧ 2≤t := by
  unfold mixed at *
  grind

theorem qabs (t : Nat) : (mixed «rav-zera» 1 1 t ↔ t=2) ∧ ¬mixed «rav-zera» 0 2 t := by
  unfold mixed at *
  grind

end Talmud.MixedQabs
