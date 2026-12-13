import VerifiedTalmud.Catalog

namespace Talmud.SuspensionPartition
open Catalog
set_option autoImplicit false

def allowed (p : Person) (n a : Nat) := p=«rabbi-shimon-shezuri» ∧ (0<n ∧ a=n)

theorem whole (n a b : Nat) (h : allowed «rabbi-shimon-shezuri» n (a+b)) (x : 0<a) (y : 0<b) : ¬allowed «rabbi-shimon-shezuri» n a ∧ ¬allowed «rabbi-shimon-shezuri» n b := by
  unfold allowed at *
  grind

theorem unique (n a b : Nat) (h : allowed «rabbi-shimon-shezuri» n a) (k : allowed «rabbi-shimon-shezuri» n b) : a=b ∧ ¬allowed «rabbi-shimon-shezuri» n (a+b) := by
  unfold allowed at *
  grind

end Talmud.SuspensionPartition
