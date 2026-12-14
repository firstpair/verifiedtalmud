import VerifiedTalmud.Catalog

namespace Talmud.SeirInference
open Catalog
set_option autoImplicit false

def route (p : Person) (s r t : Prop) := p=«rabbi-yehoshua-b-levi» ∧ ((s → r) ∧ (r → t))

theorem inference (s r t : Prop) (x : route «rabbi-yehoshua-b-levi» s r t) (h : s) : t ∧ r := by
  unfold route at *
  grind

theorem alternative : route «rabbi-yehoshua-b-levi» False False False ∧ route «rabbi-yehoshua-b-levi» False True True := by
  unfold route at *
  grind

end Talmud.SeirInference
