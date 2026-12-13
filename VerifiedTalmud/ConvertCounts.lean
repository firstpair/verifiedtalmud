import VerifiedTalmud.Catalog

namespace Talmud.ConvertCounts
open Catalog
set_option autoImplicit false

def count (p : Person) (n : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ (n=36 ∨ n=46)

theorem interval (n : Nat) (x : count «rabbi-eliezer-b-hyrcanus» n) : 36≤n ∧ n≤46 ∧ n % 10=6 := by
  unfold count at *
  grind

theorem separation (n m : Nat) (x : count «rabbi-eliezer-b-hyrcanus» n) (y : count «rabbi-eliezer-b-hyrcanus» m) (h : n<m) : n+10=m ∧ ¬ count «rabbi-eliezer-b-hyrcanus» (n+1) := by
  unfold count at *
  grind

end Talmud.ConvertCounts
