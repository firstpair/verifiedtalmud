import VerifiedTalmud.Catalog

namespace Talmud.PitcherAdmission
open Catalog
set_option autoImplicit false

def part (p : Person) (n : Nat) := p=«admon» ∧ 0<n ∧ n<10

theorem symmetric (n : Nat) (x : part «admon» n) : part «admon» (10-n) ∧ (10-n=n ↔ n=5) := by
  unfold part at *
  grind

theorem expand (n k : Nat) (x : part «admon» n) : part «admon» (n+k) ↔ k<10-n := by
  unfold part at *
  grind

end Talmud.PitcherAdmission
