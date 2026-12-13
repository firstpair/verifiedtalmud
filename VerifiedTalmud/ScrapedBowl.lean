import VerifiedTalmud.Catalog

namespace Talmud.ScrapedBowl
open Catalog
set_option autoImplicit false

def remainder (p : Person) (n a r : Nat) := p=«rabbi-shimon-b-elazar» ∧ (a≤n ∧ a+r=n)

theorem noneLeft (n a r : Nat) (x : remainder «rabbi-shimon-b-elazar» n a r) : (r=0 ↔ a=n) ∧ (a<n ↔ 0<r) := by
  unfold remainder at *
  grind

theorem share (n a r s : Nat) (x : remainder «rabbi-shimon-b-elazar» n a r) (k : 0<s) : s≤r ↔ a+s≤n ∧ a<n := by
  unfold remainder at *
  grind

end Talmud.ScrapedBowl
