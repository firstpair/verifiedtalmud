import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 86a:7. Abaye combines major and minor losses for recoverable impairment while Rava considers daily loss alone.
MODEL: Keep the accumulated daily measure independent of the two other valuations.
-/
namespace Talmud.RecoveredHandAwards
open Catalog

def test (v : Person) (m l d t : Nat) := v=«abaye» ∧ t=m+l ∨ v=«rava» ∧ t=d

theorem criterion (m l d t : Nat) (h : test «abaye» m l d t) :
    test «rava» m l d t ↔ l≤d ∧ m=d-l := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (m l t d s : Nat) (h : test «abaye» m l d t) (j : test «rava» m l d s) (k : d≤l) :
    m≤t-s ∧ (m=t-s ↔ d=l) := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.RecoveredHandAwards
