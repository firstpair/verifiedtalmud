import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 10b:2. Rabban Yohanan ben Zakkai argues from the ruler’s response to inadvertence along two independent comparisons.
MODEL: Model moral inferences about seeking atonement, not an obligation of the same offering for intentional conduct. Let r be the ruler’s initial act, c the commoner’s response and i the response to intent.
-/
namespace Talmud.RulerExampleContrast
open Catalog

def test (v : Person) (r c i : Prop) := v=«rabban-yochanan-b-zakkai» ∧ ((r → c) ∧ (r → i))

theorem criterion (c i : Prop) :
    test «rabban-yochanan-b-zakkai» True c i ∧ test «rabban-yochanan-b-zakkai» False c i ↔ c ∧ i := by
  simp [test] at * <;> grind

theorem boundary (r c i : Prop) (q : test «rabban-yochanan-b-zakkai» r c i) (h : ¬(c ↔ i)) :
    ¬r ∧ test «rabban-yochanan-b-zakkai» r i c := by
  simp [test] at * <;> grind

end Talmud.RulerExampleContrast
