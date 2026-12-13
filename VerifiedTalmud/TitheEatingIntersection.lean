import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 3:2:1-3. Rabbi Shimon proposes purchase of heave with tithe money. The discussion lists distinct restrictions on who may eat each and where.
MODEL: Combine the restrictions as an intersection, not as Rabbi Shimon’s own ruling on purchase.
-/
namespace Talmud.TitheEatingIntersection
open Catalog

def test (v : Person) (priest purified mourning inside : Prop) (heave : Prop) := v=«shimon-bar-yochai» ∧ (heave ∧ priest ∧ purified ∨ ¬heave ∧ ¬mourning ∧ inside)

theorem criterion (p q m i : Prop) :
    test «shimon-bar-yochai» p q m i True ∧ test «shimon-bar-yochai» p q m i False ↔ p ∧ q ∧ ¬m ∧ i := by
  simp [test] at * <;> grind

theorem boundary (p q m i : Prop) :
    test «shimon-bar-yochai» p q m i True ∧ ¬test «shimon-bar-yochai» p q m i False ↔ p ∧ q ∧ (m ∨ ¬i) := by
  simp [test] at * <;> grind

end Talmud.TitheEatingIntersection
