import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 95a:22. Rabban Gamliel allows two pairs of old tefillin per journey against the first opinion’s single pair.
MODEL: Use capacity for separate old pairs with a final partial load permitted. Exclude bundles and new finds.
-/
namespace Talmud.FoundPairsJourneys
open Catalog

def test (v : Person) (n j : Nat) := v=«rabban-gamliel» ∧ (n≤2*j)

theorem criterion (n j : Nat) (h : 0<j) :
    test «rabban-gamliel» n j ∧ ¬test «rabban-gamliel» n (j-1) ↔ n=2*j ∨ n+1=2*j := by
  simp [test] at * <;> grind

theorem boundary (n j : Nat) (h : test «rabban-gamliel» n j) (q : ¬test «rabban-gamliel» n (j-1)) :
    test «rabban-gamliel» (n+2) (j+1) ∧ ¬test «rabban-gamliel» (n+2) j := by
  simp [test] at * <;> grind

end Talmud.FoundPairsJourneys
