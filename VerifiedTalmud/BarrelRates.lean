import VerifiedTalmud.Catalog

namespace Talmud.BarrelRates
open Catalog
set_option autoImplicit false

def freeWages (p : Person) (s : Prop) (n : Nat) := p=«rava» ∧ s ∧ n≤99

theorem bound (n : Nat) : freeWages «rava» True n ∧ ¬freeWages «rava» False n ↔ n≤99 := by
  unfold freeWages at *
  grind

theorem balance (n k : Nat) (a : freeWages «rava» True n) : freeWages «rava» True (n+k) ↔ k≤99-n := by
  unfold freeWages at *
  grind

end Talmud.BarrelRates
