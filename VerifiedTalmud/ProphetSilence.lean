import VerifiedTalmud.Catalog

namespace Talmud.ProphetSilence
open Catalog
set_option autoImplicit false

def reasoning (p : Person) (w r c : Prop) := p=«rabbi-yonah» ∧ ((w → r) ∧ (w ∧ r → c))

theorem flight (w r c : Prop) (h : reasoning «rabbi-yonah» w r c) (x : ¬c) : ¬w ∧ reasoning «rabbi-yonah» False r c := by
  unfold reasoning at *
  grind

theorem limit (r c : Prop) : (reasoning «rabbi-yonah» False r c ∧ reasoning «rabbi-yonah» False r (¬c)) ∧ (reasoning «rabbi-yonah» True r c ↔ r ∧ c) := by
  unfold reasoning at *
  grind

end Talmud.ProphetSilence
