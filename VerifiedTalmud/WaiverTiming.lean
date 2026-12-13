import VerifiedTalmud.Catalog

namespace Talmud.WaiverTiming
open Catalog
set_option autoImplicit false

def effective (p : Person) (w m : Nat) (s : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (w<m ∧ s)

theorem timing (w m : Nat) (s : Prop) (x : effective «rabbi-yochanan-b-napacha» w m s) : ¬effective «rabbi-yochanan-b-napacha» m w s ∧ (¬effective «rabbi-yochanan-b-napacha» (w+1) m s ↔ m=w+1) := by
  unfold effective at *
  grind

theorem earlier (w m k : Nat) (s : Prop) (x : effective «rabbi-yochanan-b-napacha» w m s) : effective «rabbi-yochanan-b-napacha» (w-k) m s ∧ effective «rabbi-yochanan-b-napacha» w (m+k) s := by
  unfold effective at *
  grind

end Talmud.WaiverTiming
