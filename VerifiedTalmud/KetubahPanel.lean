import VerifiedTalmud.Catalog

namespace Talmud.KetubahPanel
open Catalog
set_option autoImplicit false

def panels (p : Person) (k c s : Nat) := p=«rabbi-meir» ∧ (k=3 ∧ c=23 ∧ s=c)

theorem difference (k c s : Nat) (x : panels «rabbi-meir» k c s) : s-k=20 ∧ k<c ∧ c=s := by
  unfold panels at *
  grind

theorem capacity (k c s n : Nat) (x : panels «rabbi-meir» k c s) : (k≤n ∧ n<s ↔ 3≤n ∧ n≤22) := by
  unfold panels at *
  grind

end Talmud.KetubahPanel
