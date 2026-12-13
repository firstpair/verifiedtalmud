import VerifiedTalmud.Catalog

namespace Talmud.PersonalPenalty
open Catalog
set_option autoImplicit false

def barred (p : Person) (a h : Prop) := p=«rav-zera» ∧ (a ∨ h)

theorem distinguish (h : Prop) : barred «rav-zera» True h ∧ ¬barred «rav-zera» False h ↔ ¬h := by
  unfold barred at *
  grind

theorem transfer (h : Prop) (x : ¬barred «rav-zera» False h) : barred «rav-zera» True h ∧ ¬h := by
  unfold barred at *
  grind

end Talmud.PersonalPenalty
