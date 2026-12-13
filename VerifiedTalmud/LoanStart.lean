import VerifiedTalmud.Catalog

namespace Talmud.LoanStart
open Catalog
set_option autoImplicit false

def exempt (p : Person) (b _t : Prop) := p=«rav-ashi» ∧ b

theorem dispute (b t : Prop) : ¬(exempt «rav-ashi» b t ↔ t) ↔ ¬(b ↔ t) := by
  unfold exempt at *
  grind

theorem shift (b t u : Prop) (h : exempt «rav-ashi» b t) : exempt «rav-ashi» b u ∧ ¬exempt «rav-ashi» (¬b) u := by
  unfold exempt at *
  grind

end Talmud.LoanStart
