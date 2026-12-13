import VerifiedTalmud.Catalog

namespace Talmud.DiscernEcho
open Catalog
set_option autoImplicit false

def rescue (p : Person) (a b c : Nat) := p=«judah» ∧ (a=1 ∧ b=2 ∧ c=3)

theorem matching (a b c : Nat) (h : rescue «judah» a b c) : a+b=c ∧ a<c ∧ b<c := by
  unfold rescue at *
  grind

theorem omission (a b c u v : Nat) (h : rescue «judah» a b c) (x : u≤a) (y : v≤b) : (u+v=c ↔ u=a ∧ v=b) := by
  unfold rescue at *
  grind

end Talmud.DiscernEcho
