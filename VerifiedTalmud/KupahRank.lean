import VerifiedTalmud.Catalog

namespace Talmud.KupahRank
open Catalog
set_option autoImplicit false

def heat (p : Person) (s k o : Nat) := p=«rav-ashi» ∧ (s<k ∧ k<o)

theorem room (s k o : Nat) (x : heat «rav-ashi» s k o) : s+2≤o ∧ ¬heat «rav-ashi» k s o := by
  unfold heat at *
  grind

theorem unique (s k o : Nat) (x : heat «rav-ashi» s k o) (y : o=s+2) : k=s+1 ∧ k+1=o := by
  unfold heat at *
  grind

end Talmud.KupahRank
