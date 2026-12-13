import VerifiedTalmud.Catalog

namespace Talmud.OutsideObserver
open Catalog
set_option autoImplicit false

def privateCase (p : Person) (l r : Nat) := p=«rav-ashi» ∧ l+r=1 ∧ 2+l≤2

theorem remote (l r : Nat) (x : privateCase «rav-ashi» l r) : r=1 ∧ l=0 ∧ 2+l+r=3 := by
  unfold privateCase at *
  grind

theorem distinction (l r : Nat) (x : l+r=1) : ¬privateCase «rav-ashi» l r ↔ 2+l=3 := by
  unfold privateCase at *
  grind

end Talmud.OutsideObserver
