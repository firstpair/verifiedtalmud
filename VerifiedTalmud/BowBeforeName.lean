import VerifiedTalmud.Catalog

namespace Talmud.BowBeforeName
open Catalog
set_option autoImplicit false

def bow (p : Person) (b s n : Nat) := p=«rav» ∧ (b<s ∧ s=n)

theorem before (b s n : Nat) (x : bow «rav» b s n) : b<n ∧ ¬(n≤b) := by
  unfold bow at *
  grind

theorem delay (b s n k : Nat) (x : bow «rav» b s n) : (bow «rav» b (s+k) n ↔ k=0) ∧ bow «rav» b (s+k) (n+k) := by
  unfold bow at *
  grind

end Talmud.BowBeforeName
