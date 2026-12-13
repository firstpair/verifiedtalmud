import VerifiedTalmud.Catalog

namespace Talmud.TreasuryFallback
open Catalog
set_option autoImplicit false

def needed (p : Person) (a b c n : Nat) := p=«rabbi-meir» ∧ (a+b+c<n)

theorem last (a b c n : Nat) (x : needed «rabbi-meir» a b c n) : a+b<n ∧ c<n-(a+b) := by
  unfold needed at *
  grind

theorem reserve (a b c n r : Nat) (x : needed «rabbi-meir» a b c n) : ¬ needed «rabbi-meir» a b (c+r) n ↔ n-(a+b+c)≤r := by
  unfold needed at *
  grind

end Talmud.TreasuryFallback
