import VerifiedTalmud.Catalog

namespace Talmud.CommonService
open Catalog
set_option autoImplicit false

def service (p : Person) (i r c : Prop) := p=«rav-yosef-b-chiyya» ∧ ((c → i ∧ r))

theorem objection (i r : Prop) (x : i) (h : ¬r) : (i ∧ ¬r) ∧ service «rav-yosef-b-chiyya» i r False ∧ ¬service «rav-yosef-b-chiyya» i r True := by
  unfold service at *
  grind

theorem response (i r : Prop) (h : service «rav-yosef-b-chiyya» i r True) : ¬(i ∧ ¬r) ∧ service «rav-yosef-b-chiyya» i r False := by
  unfold service at *
  grind

end Talmud.CommonService
