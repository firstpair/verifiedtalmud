import VerifiedTalmud.Catalog

namespace Talmud.SaltFingerReadings
open Catalog
set_option autoImplicit false

def count (p : Person) (n : Nat) := p=«rabbi-yehudah-b-ilai» ∧ n=1 ∨ p=«rabbi-yose-b-chalafta» ∧ n=2

theorem transition (n : Nat) : (count «rabbi-yehudah-b-ilai» n ↔ count «rabbi-yose-b-chalafta» (n+1)) ∧ ¬(count «rabbi-yehudah-b-ilai» n ∧ count «rabbi-yose-b-chalafta» n) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold count at *
  grind

theorem mnemonic (a b : Nat) (x : count «rabbi-yehudah-b-ilai» a ∨ count «rabbi-yose-b-chalafta» a) (y : count «rabbi-yehudah-b-ilai» b ∨ count «rabbi-yose-b-chalafta» b) : (a+b=3 ↔ a≠b) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold count at *
  grind

end Talmud.SaltFingerReadings
