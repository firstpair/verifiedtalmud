import VerifiedTalmud.Catalog

namespace Talmud.MaaserMajority
open Catalog
set_option autoImplicit false

def conflict (p : Person) (v f : Nat) (r : Prop) := p=«hizkiyah-b-hiyya» ∧ v<f ∧ r

theorem separate (v f : Nat) (r : Prop) (h : conflict «hizkiyah-b-hiyya» v f r) : f-v>0 ∧ ¬conflict «hizkiyah-b-hiyya» v f False := by
  unfold conflict at *
  grind

theorem threshold (v f k : Nat) (r : Prop) (a : r) (h : f≤v) : conflict «hizkiyah-b-hiyya» v (f+k) r ↔ v-f<k := by
  unfold conflict at *
  grind

end Talmud.MaaserMajority
