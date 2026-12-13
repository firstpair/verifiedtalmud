import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 5:2:3. Rabbi Jonah challenges the vineyard parallel by contrasting graveyard status after spacing changes.
MODEL: Restrict to known moves from spaced to crowded or vice versa, and track the affirmative graveyard determination. A separate disagreement concerns vines found crowded with unknown history.
-/
namespace Talmud.GraveSpacingHistory
open Catalog

def test (v : Person) (o c s : Prop) := v=«rabbi-yonah» ∧ ((o ↔ ¬c) ∧ (s ↔ o))

theorem criterion (o c s : Prop) (h : test «rabbi-yonah» o c s) :
    (s ↔ ¬c) ∧ ¬test «rabbi-yonah» o c (¬s) := by
  simp [test] at * <;> grind

theorem boundary (o c s : Prop) (h : test «rabbi-yonah» o c s) :
    test «rabbi-yonah» c o (¬s) ∧ ¬test «rabbi-yonah» c o s := by
  simp [test] at * <;> grind

end Talmud.GraveSpacingHistory
