import VerifiedTalmud.Catalog
/-! 28a:9. CALCULATION Only the unexpired portion of the thirty days carries over. -/
namespace Talmud.FirstbornGraceDays
open Catalog

def afterYear (p : Person) (remaining : Nat) := if p = «rabbi-elazar-b-pedat» then 30-remaining else 0

theorem split (n : Nat) (h : n ≤ 30) :
    n + afterYear «rabbi-elazar-b-pedat» n = 30 ∧ (afterYear «rabbi-elazar-b-pedat» n = n ↔ n = 15) := by
  simp [afterYear]; omega

theorem expires (n : Nat) : 0 < afterYear «rabbi-elazar-b-pedat» n ↔ n < 30 := by simp [afterYear]; omega

end Talmud.FirstbornGraceDays
