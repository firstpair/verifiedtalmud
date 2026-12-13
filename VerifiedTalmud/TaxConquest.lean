import VerifiedTalmud.Catalog

namespace Talmud.TaxConquest
open Catalog
set_option autoImplicit false

def hippos (p : Person) (t c e : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (e ∧ (t → c))

theorem challenge (t c e : Prop) (h : hippos «rabbi-yehoshua-b-levi» t c e) (x : t) : ¬(c → ¬e) := by
  unfold hippos at *
  grind

theorem resolution (t c e : Prop) (h : hippos «rabbi-yehoshua-b-levi» t c e) (r : c → ¬e) : ¬c ∧ ¬t := by
  unfold hippos at *
  grind

end Talmud.TaxConquest
