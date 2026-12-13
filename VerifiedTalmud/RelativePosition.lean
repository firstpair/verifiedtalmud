import VerifiedTalmud.Catalog

namespace Talmud.RelativePosition
open Catalog
set_option autoImplicit false

def positions (p : Person) (a b c n : Nat) := p=«abaye» ∧ 1≤a ∧ a<b ∧ b<c ∧ c≤n

theorem room (a b c n : Nat) (h : positions «abaye» a b c n) : 3≤n ∧ (a-1)+(b-a-1)+(c-b-1)+(n-c)=n-3 := by
  unfold positions at *
  grind

theorem gap (n : Nat) : positions «abaye» 1 2 4 n ↔ 4≤n := by
  unfold positions at *
  grind

end Talmud.RelativePosition
