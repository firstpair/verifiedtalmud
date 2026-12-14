import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 12a:15. Rava challenges Abaye’s argument from matching judgments by proposing a shared constellation.
MODEL: Model a match as explained either by inspiration or by the proposed alternative. No causal claim is implied.
-/
namespace Talmud.ConstellationCountermodel
open Catalog

def test (v w : Person) (m i p : Prop) := v=«abaye» ∧ w=«rava» ∧ ((m → i ∨ p))

theorem criterion (m p : Prop) :
    test «abaye» «rava» m True p ∧ ¬test «abaye» «rava» m False p ↔ m ∧ ¬p := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (m i : Prop) (q : m) :
    test «abaye» «rava» m i True ∧ ¬test «abaye» «rava» m i False ↔ ¬i := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.ConstellationCountermodel
