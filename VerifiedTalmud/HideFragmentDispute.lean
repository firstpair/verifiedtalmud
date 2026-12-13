import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 124a:19. Rabbi Yishmael and Rabbi Akiva differ over carrying two half measures on a hide.
MODEL: Track contact and carrying on the hide together. For Rabbi Akiva also record the concession for movement on another support. Leave the latter unspecified for Rabbi Yishmael.
-/
namespace Talmud.HideFragmentDispute
open Catalog

def test (v : Person) (c m x : Prop) := ¬c ∧ (v=«rabbi-yishmael-b-elisha» ∧ m ∨ v=«rabbi-akiva» ∧ ¬m ∧ x)

theorem criterion (c m x : Prop) (h : test «rabbi-yishmael-b-elisha» c m x ∨ test «rabbi-akiva» c m x) :
    (m ↔ test «rabbi-yishmael-b-elisha» c m x) ∧ ¬c := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

theorem boundary (c m x : Prop) (h : test «rabbi-yishmael-b-elisha» c m x) :
    test «rabbi-akiva» c (¬m) x ↔ x := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

end Talmud.HideFragmentDispute
