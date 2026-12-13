import VerifiedTalmud.Catalog

namespace Talmud.WarpClasses
open Catalog
set_option autoImplicit false

def addition (p : Person) (a c t : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((a → t) ∧ (c → ¬t))

theorem reading (a c t : Prop) (x : addition «rabbi-yehudah-b-ilai» a c t) (y : a) : t ∧ ¬c := by
  unfold addition at *
  grind

theorem independence (a c t : Prop) (x : addition «rabbi-yehudah-b-ilai» a c t) : (c → ¬a) ∧ addition «rabbi-yehudah-b-ilai» False False t := by
  unfold addition at *
  grind

end Talmud.WarpClasses
