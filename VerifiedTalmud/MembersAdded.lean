import VerifiedTalmud.Catalog

namespace Talmud.MembersAdded
open Catalog
set_option autoImplicit false

def enough (p : Person) (n : Nat) := (p=«rabbi-yehudah-b-ilai» ∧ n≥2) ∨ (p=«rabbi-yose-b-chalafta» ∧ n≥1)

theorem single (n : Nat) : (enough «rabbi-yose-b-chalafta» n ∧ ¬enough «rabbi-yehudah-b-ilai» n) ↔ n=1 := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold enough at *
  grind

theorem newcomer (n : Nat) (x : enough «rabbi-yose-b-chalafta» n) : enough «rabbi-yehudah-b-ilai» (n+1) ∧ enough «rabbi-yose-b-chalafta» (n+1) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold enough at *
  grind

end Talmud.MembersAdded
