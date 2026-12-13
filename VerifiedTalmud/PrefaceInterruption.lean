import VerifiedTalmud.Catalog

namespace Talmud.PrefaceInterruption
open Catalog
set_option autoImplicit false

def contiguous (p : Person) (e a i : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((i ↔ ¬e ∨ ¬a))

theorem both (e a i : Prop) (x : contiguous «rabbi-yochanan-b-napacha» e a i) (h : ¬i) : e ∧ a := by
  unfold contiguous at *
  grind

theorem comparison (e a : Prop) : (contiguous «rabbi-yochanan-b-napacha» e a False ∧ ¬contiguous «rabbi-yochanan-b-napacha» e (¬a) False) ↔ e ∧ a := by
  unfold contiguous at *
  grind

end Talmud.PrefaceInterruption
