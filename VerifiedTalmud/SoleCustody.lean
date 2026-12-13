import VerifiedTalmud.Catalog

namespace Talmud.SoleCustody
open Catalog
set_option autoImplicit false

def valid (p : Person) (w s : Nat) (v : Prop) := p=«rav-chisda» ∧ (v ↔ w=s)

theorem single (w s : Nat) (v : Prop) (x : valid «rav-chisda» w s v) : (¬v ↔ w≠s) ∧ valid «rav-chisda» s w v := by
  unfold valid at *
  grind

theorem temporary (w s u : Nat) (v : Prop) (x : valid «rav-chisda» w s v) (h : ¬v) (y : valid «rav-chisda» w u True) : s≠u ∧ valid «rav-chisda» u s False := by
  unfold valid at *
  grind

end Talmud.SoleCustody
