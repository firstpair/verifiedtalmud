import VerifiedTalmud.Catalog

namespace Talmud.ConfessionLimit
open Catalog
set_option autoImplicit false

def meets (p : Person) (b c t : Nat) := p=«rabbi-yehudah-b-ilai» ∧ b≤t ∨ p=«shimon-bar-yochai» ∧ c≤t

theorem gap (b c t : Nat) : meets «rabbi-yehudah-b-ilai» b c t ∧ ¬meets «shimon-bar-yochai» b c t ↔ b≤t ∧ t<c := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold meets at *
  grind

theorem ordered (b c t : Nat) (h : b≤c) (x : meets «shimon-bar-yochai» b c t) : meets «rabbi-yehudah-b-ilai» b c t ∧ c-b≤t-b := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold meets at *
  grind

end Talmud.ConfessionLimit
