import VerifiedTalmud.Catalog

namespace Talmud.CordMajority
open Catalog
set_option autoImplicit false

def majority (p : Person) (m n : Nat) := p=«rav» ∧ (m≤n ∧ n<2*m)

theorem partition (m n : Nat) (h : m≤n) : (majority «rav» m n ∨ majority «rav» (n-m) n) ↔ 2*m≠n := by
  unfold majority at *
  grind

theorem gap (m n d : Nat) (h : majority «rav» m n) (k : d≤m) : ¬majority «rav» (m-d) n ↔ 2*m-n≤2*d := by
  unfold majority at *
  grind

end Talmud.CordMajority
