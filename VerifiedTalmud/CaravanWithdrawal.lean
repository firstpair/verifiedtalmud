import VerifiedTalmud.Catalog

namespace Talmud.CaravanWithdrawal
open Catalog
set_option autoImplicit false

def own (p : Person) (r s : Nat) (u : Prop) := p=«rava» ∧ r<s ∧ u

theorem delay (r s k : Nat) (u : Prop) (a : own «rava» r s u) : own «rava» (r+k) s u ↔ k<s-r := by
  unfold own at *
  grind

theorem divide (r s t : Nat) (u : Prop) (x : own «rava» r t u) : ¬own «rava» r s u ↔ s≤r := by
  unfold own at *
  grind

end Talmud.CaravanWithdrawal
