import VerifiedTalmud.Catalog

namespace Talmud.PromiseWithdrawal
open Catalog
set_option autoImplicit false

def sincere (p : Person) (s r d : Nat) := p=«rabbi-yaakov-b-zavdi» ∧ (s<r ∧ s<d ∧ d≤r)

theorem distinction (s r d : Nat) (x : sincere «rabbi-yaakov-b-zavdi» s r d) : d>s ∧ ¬sincere «rabbi-yaakov-b-zavdi» d r s := by
  unfold sincere at *
  grind

theorem possibility (s r : Nat) : (∃ d, sincere «rabbi-yaakov-b-zavdi» s r d) ↔ s<r := by
  unfold sincere at *
  grind

end Talmud.PromiseWithdrawal
