import VerifiedTalmud.Catalog

namespace Talmud.AgrippaHonor
open Catalog
set_option autoImplicit false

def waiver (p : Person) (m q : Prop) := p=«rav-ashi» ∧ ((¬m → ¬q))

theorem exceptional (m q : Prop) (x : waiver «rav-ashi» m q) (y : q) : m ∧ ¬waiver «rav-ashi» False q := by
  unfold waiver at *
  grind

theorem ordinary (m : Prop) : (waiver «rav-ashi» m True ∧ waiver «rav-ashi» m False) ↔ m := by
  unfold waiver at *
  grind

end Talmud.AgrippaHonor
