import VerifiedTalmud.Catalog

namespace Talmud.HarpExpansion
open Catalog
set_option autoImplicit false

def strings (p : Person) (t m w : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (t=7 ∧ m=8 ∧ w=10)

theorem increments (t m w : Nat) (h : strings «rabbi-yehudah-b-ilai» t m w) : w-m=2*(m-t) ∧ m+m<t+w := by
  unfold strings at *
  grind

theorem noUniform (t m w : Nat) (h : strings «rabbi-yehudah-b-ilai» t m w) : ¬∃ k, m=t+k ∧ w=m+k := by
  unfold strings at *
  grind

end Talmud.HarpExpansion
