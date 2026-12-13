import VerifiedTalmud.Catalog

namespace Talmud.MendableClothes
open Catalog
set_option autoImplicit false

def garments (p : Person) (n r : Nat) := p=«rabbi-chiyya» ∧ r=n ∨ p=«bar-kappara» ∧ r=1

theorem agreement (n r : Nat) : (garments «rabbi-chiyya» n r ∧ garments «bar-kappara» n r) ↔ n=1 ∧ r=1 := by
  have distinct : «rabbi-chiyya» ≠ «bar-kappara» := by decide
  unfold garments at *
  grind

theorem additional (n r s k : Nat) (x : garments «rabbi-chiyya» n r) (y : garments «bar-kappara» n s) (h : 1≤n) : garments «rabbi-chiyya» (n+k) (r+k) ∧ garments «bar-kappara» (n+k) s ∧ r+k-s=r-s+k := by
  have distinct : «rabbi-chiyya» ≠ «bar-kappara» := by decide
  unfold garments at *
  grind

end Talmud.MendableClothes
