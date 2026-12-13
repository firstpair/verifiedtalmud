import VerifiedTalmud.Catalog

namespace Talmud.ShiftedReading
open Catalog
set_option autoImplicit false

def quorum (p : Person) (n : Nat) (s : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (s → 10≤n)

theorem short (n k : Nat) (h : n<10) : (quorum «rav-yehudah-b-yechezkel» (n+k) True ↔ 10-n≤k) ∧ ¬quorum «rav-yehudah-b-yechezkel» n True := by
  unfold quorum at *
  grind

theorem loss (n k : Nat) (x : quorum «rav-yehudah-b-yechezkel» n True) (h : k≤n) : (¬quorum «rav-yehudah-b-yechezkel» (n-k) True ↔ n-10<k) ∧ (quorum «rav-yehudah-b-yechezkel» n False) := by
  unfold quorum at *
  grind

end Talmud.ShiftedReading
