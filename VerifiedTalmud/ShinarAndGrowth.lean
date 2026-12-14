import VerifiedTalmud.Catalog

namespace Talmud.ShinarAndGrowth
open Catalog
set_option autoImplicit false

def journey (p : Person) (b m r : Nat) := p=«rav-zera» ∧ (b≤m ∧ m≤r)

theorem limits (b m r : Nat) (h : journey «rav-zera» b m r) : b≤r ∧ (r-b=(r-m)+(m-b)) := by
  unfold journey at *
  grind

theorem notDated (b r : Nat) (h : b<r) : journey «rav-zera» b b r ∧ journey «rav-zera» b r r ∧ ¬(∀ m : Nat, journey «rav-zera» b m r → b=m) := by
  unfold journey at *
  grind

end Talmud.ShinarAndGrowth
