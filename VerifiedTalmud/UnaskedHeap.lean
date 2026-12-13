import VerifiedTalmud.Catalog

namespace Talmud.UnaskedHeap
open Catalog
set_option autoImplicit false

def division (p : Person) (c i r : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((i ∧ ¬c → ¬r) ∧ (i ∧ c → r))

theorem distinction (c i r : Prop) (h : division «rabbi-shimon-b-lakish» c i r) (x : i) : (r ↔ c) ∧ (¬r ↔ ¬c) := by
  unfold division at *
  grind

theorem contrast (i r : Prop) (h : division «rabbi-shimon-b-lakish» True i r) (k : division «rabbi-shimon-b-lakish» False i r) : ¬i := by
  unfold division at *
  grind

end Talmud.UnaskedHeap
