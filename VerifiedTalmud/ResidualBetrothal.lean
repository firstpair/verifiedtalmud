import VerifiedTalmud.Catalog

namespace Talmud.ResidualBetrothal
open Catalog
set_option autoImplicit false

def enough (p : Person) (v c t : Nat) := (p=«shimon-bar-yochai» ∧ t≤v) ∨ (p=«rabbi-yehudah-b-ilai» ∧ c+t≤v)

theorem residual (v c t : Nat) (h : c≤v) : enough «rabbi-yehudah-b-ilai» v c t ↔ t≤v-c := by
  have distinct : «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold enough at *
  grind

theorem split (v c t : Nat) : (enough «shimon-bar-yochai» v c t ∧ ¬ enough «rabbi-yehudah-b-ilai» v c t) ↔ t≤v ∧ v<t+c := by
  have distinct : «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold enough at *
  grind

end Talmud.ResidualBetrothal
