import VerifiedTalmud.Catalog

namespace Talmud.TemporaryBlemish
open Catalog
set_option autoImplicit false

def sufficient (p : Person) (l s : Nat) := p=«rabbi-yose-b-yehudah» ∧ l≤s

theorem distinct (l s : Nat) (a : 0<s) : ¬sufficient «rabbi-yose-b-yehudah» l s ↔ s<l ∧ 1<l := by
  unfold sufficient at *
  grind

theorem increase (l s k : Nat) (a : ¬sufficient «rabbi-yose-b-yehudah» l s) : sufficient «rabbi-yose-b-yehudah» l (s+k) ↔ l-s≤k := by
  unfold sufficient at *
  grind

end Talmud.TemporaryBlemish
