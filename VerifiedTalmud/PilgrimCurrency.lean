import VerifiedTalmud.Catalog

namespace Talmud.PilgrimCurrency
open Catalog
set_option autoImplicit false

def payment (p : Person) (e c b : Prop) := p=«rav-yosef-b-chiyya» ∧ ((e → c) ∧ (c → ¬b))

theorem exception (e c b : Prop) (h : payment «rav-yosef-b-chiyya» e c b) (x : b) : ¬c ∧ ¬e := by
  unfold payment at *
  grind

theorem insufficient : payment «rav-yosef-b-chiyya» False False False ∧ ¬payment «rav-yosef-b-chiyya» True False False := by
  unfold payment at *
  grind

end Talmud.PilgrimCurrency
