import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 34a:3-5. Rav confines the restriction on reversing a favorable argument to deliberation rather than the day as a whole.
MODEL: Compare favorable positions before and after a transition. At final judgment this particular restriction no longer applies. The next day can contain both stages.
-/
namespace Talmud.DeliberationStageChange
open Catalog

def test (v : Person) (f a b : Prop) := v=«rav» ∧ ((¬f → a → b))

theorem criterion (a b c : Prop) (h : test «rav» False a b) (q : test «rav» False b c) :
    test «rav» False a c ∧ (a → c) := by
  simp [test] at * <;> grind

theorem boundary (a b c : Prop) (h : test «rav» False a b) (q : a) :
    test «rav» True b c ∧ (¬test «rav» False b c ↔ ¬c) := by
  simp [test] at * <;> grind

end Talmud.DeliberationStageChange
