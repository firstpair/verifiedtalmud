import VerifiedTalmud.Catalog

namespace Talmud.PaymentAfterLoss
open Catalog
set_option autoImplicit false

def delayed (authority : Person) (l t p : Nat) := authority=«rav-yehudah-b-yechezkel» ∧ (p≤t ∧ p≤l)

theorem failed (l t p : Nat) (k : l<p) : ¬delayed «rav-yehudah-b-yechezkel» l t p ∧ ¬delayed «rav-yehudah-b-yechezkel» l p p := by
  unfold delayed at *
  grind

theorem timing (l t p : Nat) (k : p≤l) : (delayed «rav-yehudah-b-yechezkel» l t p ↔ p≤t) ∧ delayed «rav-yehudah-b-yechezkel» l l p := by
  unfold delayed at *
  grind

end Talmud.PaymentAfterLoss
