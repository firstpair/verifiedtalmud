import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 31a:7-9. Hillel’s example of David prompts the convert’s inference against his own eligibility.
MODEL: Track the barrier for David and the convert. If it applies even to the king, the proposed comparison extends it to the convert. Model successful appointment as incompatible with the latter barrier.
-/
namespace Talmud.ConvertRoyalComparison
open Catalog

def test (v w : Person) (d k p : Prop) := v=«hillel» ∧ w=«king-david» ∧ ((d → k) ∧ (k → ¬p))

theorem criterion (d k p : Prop) (h : test «hillel» «king-david» d k p) (s : d) :
    k ∧ ¬p ∧ ¬test «hillel» «king-david» d (¬k) p := by
  simp [test,«hillel»,«king-david»] at * <;> grind

theorem boundary (d p : Prop) :
    test «hillel» «king-david» d True p ∨ test «hillel» «king-david» d False p ↔ ¬(d ∧ p) := by
  simp [test,«hillel»,«king-david»] at * <;> grind

end Talmud.ConvertRoyalComparison
