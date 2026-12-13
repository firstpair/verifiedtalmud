import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 77a:5. Abaye offers two challenges to transferring a quarter-log conversion between blood and wine.
MODEL: Let b and x be the respective starting volumes yielding an olive bulk, q the quarter-log, in common units. Test both suggested strict differences.
-/
namespace Talmud.AbayeViscosityGap
open Catalog

def test (v : Person) (b x q : Nat) := v=«abaye» ∧ ((b<q ∧ q=x) ∨ (b=q ∧ q<x))

theorem criterion (b x q : Nat) (h : test «abaye» b x q) :
    b<x ∧ b≤q ∧ q≤x ∧ ¬(b=q ∧ x=q) := by
  simp [test] at * <;> grind

theorem boundary (b x : Nat) (h : b<x) :
    test «abaye» b x b ∧ test «abaye» b x x ∧ (∀ t, test «abaye» b x t → t=b ∨ t=x) := by
  simp [test] at * <;> grind

end Talmud.AbayeViscosityGap
