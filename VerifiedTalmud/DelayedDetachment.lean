import VerifiedTalmud.Catalog

namespace Talmud.DelayedDetachment
open Catalog
set_option autoImplicit false

def takes (p : Person) (d t : Nat) (c : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (c ∧ d≤t)

theorem contrast (d t : Nat) (h : d>0) (x : takes «rabbi-yochanan-b-napacha» d t True) : ¬takes «rabbi-yochanan-b-napacha» d 0 True ∧ 0<t := by
  unfold takes at *
  grind

theorem delay (d t k : Nat) (x : takes «rabbi-yochanan-b-napacha» d t True) : takes «rabbi-yochanan-b-napacha» (d+k) t True ↔ k≤t-d := by
  unfold takes at *
  grind

end Talmud.DelayedDetachment
