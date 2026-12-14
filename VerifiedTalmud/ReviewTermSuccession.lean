import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 28a:22. Rav Ashi requests thirty days of review and the reply insists on nonoverlapping leadership.
MODEL: Model a full thirty-unit term against a fixed succession point using half-open intervals, without fixing the counting of calendar dates.
-/
namespace Talmud.ReviewTermSuccession
open Catalog

def test (v : Person) (s h : Nat) := v=«rav-ashi» ∧ (s+30≤h)

theorem criterion (s h k : Nat) (q : test «rav-ashi» s h) :
    test «rav-ashi» (s+k) h ↔ k≤h-s-30 := by
  simp [test] at * <;> grind

theorem boundary (s h : Nat) :
    test «rav-ashi» s h ∧ ¬test «rav-ashi» (s+1) h ↔ s+30=h := by
  simp [test] at * <;> grind

end Talmud.ReviewTermSuccession
