import VerifiedTalmud.Catalog

namespace Talmud.MinuteLeaven
open Catalog
set_option autoImplicit false

def minute (p : Person) (l o : Nat) := p=«shimon-bar-yochai» ∧ (0<l ∧ l<o)

theorem possible (o : Nat) : (∃ l, minute «shimon-bar-yochai» l o) ↔ 1<o := by
  unfold minute at *
  grind

theorem joining (l o : Nat) (x : minute «shimon-bar-yochai» l o) : ¬minute «shimon-bar-yochai» (l+l) o ↔ o≤2*l := by
  unfold minute at *
  grind

end Talmud.MinuteLeaven
