import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 54a:2. Shmuel distinguishes improvement of the palm from gathering fodder using the pattern on its sides.
MODEL: Treat the two sides as counts of branches taken, with no inference about other methods of acquisition.
-/
namespace Talmud.PalmPruningEvidence
open Catalog

def test (v : Person) (l r : Nat) := v=«shmuel-(amora)» ∧ (0<l ∧ 0<r)

theorem criterion (l r : Nat) (q : l+r=2) :
    test «shmuel-(amora)» l r ↔ l=1 ∧ r=1 := by
  simp [test] at * <;> grind

theorem boundary (l r k : Nat) (q : k≤l) :
    test «shmuel-(amora)» (l-k) (r+k) ↔ k<l ∧ (0<r ∨ 0<k) := by
  simp [test] at * <;> grind

end Talmud.PalmPruningEvidence
