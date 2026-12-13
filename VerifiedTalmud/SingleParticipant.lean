import VerifiedTalmud.Catalog

namespace Talmud.SingleParticipant
open Catalog
set_option autoImplicit false

def participant (p : Person) (n : Nat) := p=«rabbi-yehudah-b-ilai» ∧ 2≤n ∨ p=«rabbi-yose-b-chalafta» ∧ 1≤n

theorem exception (n : Nat) : (participant «rabbi-yose-b-chalafta» n ∧ ¬participant «rabbi-yehudah-b-ilai» n) ↔ n=1 := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold participant at *
  grind

theorem withdrawal (n : Nat) (x : participant «rabbi-yehudah-b-ilai» n) : participant «rabbi-yose-b-chalafta» (n-1) ∧ (¬participant «rabbi-yehudah-b-ilai» (n-1) ↔ n=2) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold participant at *
  grind

end Talmud.SingleParticipant
