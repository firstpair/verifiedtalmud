import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sukkah 3:11:4. Rabbi Ila’s report of Jerusalem practice contrasts handing the lulav to a companion with leaving it on the ground.
MODEL: Track the listed activities requiring free hands, the companion handoff and avoiding ground placement. Model continuity of the reported handling, not a universal ban on other transfer.
-/
namespace Talmud.LulavHandoffContinuity
open Catalog

def test (v : Person) (s r t g : Prop) := v=«rabbi-ila-jerusalem» ∧ (¬g ∧ ((s ∨ r) → t))

theorem criterion (s r t g : Prop) :
    test «rabbi-ila-jerusalem» s r t g ∧ ¬test «rabbi-ila-jerusalem» s r False g ↔ ¬g ∧ t ∧ (s ∨ r) := by
  simp [test] at * <;> grind

theorem boundary (s r t g : Prop) (h : ¬test «rabbi-ila-jerusalem» s r t g) :
    test «rabbi-ila-jerusalem» s r True g ↔ ¬g ∧ ¬t ∧ (s ∨ r) := by
  simp [test] at * <;> grind

end Talmud.LulavHandoffContinuity
