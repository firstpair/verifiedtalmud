import VerifiedTalmud.Catalog

namespace Talmud.ConvertDelay
open Catalog
set_option autoImplicit false

def allowed (p : Person) (m : Nat) := p=«rabbi-yose-b-chalafta» ∨ (p=«rabbi-yehudah-b-ilai» ∧ 3≤m)

theorem gap (m : Nat) : (allowed «rabbi-yose-b-chalafta» m ∧ ¬allowed «rabbi-yehudah-b-ilai» m) ↔ m<3 := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold allowed at *
  grind

theorem wait (m k : Nat) (x : ¬allowed «rabbi-yehudah-b-ilai» m) : (allowed «rabbi-yehudah-b-ilai» (m+k) ∧ allowed «rabbi-yose-b-chalafta» (m+k)) ↔ 3-m≤k := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold allowed at *
  grind

end Talmud.ConvertDelay
