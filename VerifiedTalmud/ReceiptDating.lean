import VerifiedTalmud.Catalog

namespace Talmud.ReceiptDating
open Catalog
set_option autoImplicit false

def risk (p : Person) (r n : Nat) := p=«rabbi-yose-b-chalafta» ∧ r<n

theorem interval (r n : Nat) : (risk «rabbi-yose-b-chalafta» r n ∧ ¬risk «rabbi-yehudah-b-ilai» r n) ↔ r<n := by
  have d : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold risk at *
  grind

theorem delay (r n k : Nat) (h : risk «rabbi-yose-b-chalafta» r n) : ¬risk «rabbi-yose-b-chalafta» (r+k) n ↔ n-r≤k := by
  unfold risk at *
  grind

end Talmud.ReceiptDating
