import VerifiedTalmud.Catalog

namespace Talmud.SpentSela
open Catalog
set_option autoImplicit false

def effective (p : Person) (t : Nat) (m : Prop) := p=«rav» ∧ (30≤t ∧ m)

theorem spent (s t : Nat) (m : Prop) (h : effective «rav» t m) (x : s<30) : s<t ∧ ¬effective «rav» s m ∧ effective «rav» 30 m := by
  unfold effective at *
  grind

theorem loan (t : Nat) (m : Prop) (h : effective «rav» t m) : ¬effective «rav» t False ∧ effective «rav» (t+1) m := by
  unfold effective at *
  grind

end Talmud.SpentSela
