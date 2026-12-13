import VerifiedTalmud.Catalog

namespace Talmud.LupineLoss
open Catalog
set_option autoImplicit false

def small (p : Person) (v a b : Nat) := p=«rabbi-chiyya-b-abba» ∧ (a<v ∧ b<v)

theorem combine (v a b : Nat) (x : small «rabbi-chiyya-b-abba» v a b) : (v≤a+b ↔ v-a≤b) ∧ a+b<2*v := by
  unfold small at *
  grind

theorem witness (v : Nat) (x : 2≤v) : small «rabbi-chiyya-b-abba» v (v-1) 1 ∧ v-1+1=v := by
  unfold small at *
  grind

end Talmud.LupineLoss
