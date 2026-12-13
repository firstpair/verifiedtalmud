import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 7:1:13. Azariah proposes intentional conduct. The reply argues from failure to combine even without a dividing error to the stronger barrier.
MODEL: Use a monotonicity premise specific to the reply. The dish objection warns against assuming that division alone decides combination.
-/
namespace Talmud.AggregationObjection
open Catalog

def test (v : Person) (intentional error stronger : Prop) := v=«rebbi-azariah» ∧ (stronger → error → intentional)

theorem criterion (i e s : Prop) (h : test «rebbi-azariah» i e s) (k : ¬i) :
    e → ¬s := by
  simp [test] at * <;> grind

theorem boundary (e s : Prop) :
    test «rebbi-azariah» False e s ∧ ¬test «rebbi-azariah» False e True ↔ e ∧ ¬s := by
  simp [test] at * <;> grind

end Talmud.AggregationObjection
