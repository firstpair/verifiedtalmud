import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 3:2:18. Rabban Yohanan ben Zakkai reasons from the prince’s response to inadvertence in two directions.
MODEL: Track willingness to take responsibility for deliberate wrongdoing and similar conduct by a commoner. Interpret the exhortations as conditional implications without imposing a specific offering for intentional wrongdoing.
-/
namespace Talmud.PrinceTwoInferences
open Catalog

def test (v : Person) (p i c : Prop) := v=«rabban-yochanan-b-zakkai» ∧ ((p → i) ∧ (p → c))

theorem criterion (i c : Prop) :
    (test «rabban-yochanan-b-zakkai» True i c ↔ i ∧ c) ∧ (¬test «rabban-yochanan-b-zakkai» True i c ↔ ¬i ∨ ¬c) := by
  simp [test] at * <;> grind

theorem boundary (p i c : Prop) (q : test «rabban-yochanan-b-zakkai» p i c) :
    (¬test «rabban-yochanan-b-zakkai» p (¬i) c ↔ p) ∧ (¬test «rabban-yochanan-b-zakkai» p i (¬c) ↔ p) := by
  simp [test] at * <;> grind

end Talmud.PrinceTwoInferences
