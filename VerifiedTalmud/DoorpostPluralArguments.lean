import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 34a:9-10. Yishmael reduces the repeated plural to one. Akiva treats a single post as sufficient unless two are explicit.
MODEL: Compare textual minima with and without repetition and give explicit numerals precedence. Other doorway conditions are fixed.
-/
namespace Talmud.DoorpostPluralArguments
open Catalog

def test (v : Person) (repeated explicitTwo : Prop) (posts : Nat) := 2≤posts ∨ posts=1 ∧ ¬explicitTwo ∧ (v=«rabbi-akiva» ∨ v=«rabbi-yishmael-b-elisha» ∧ repeated)

theorem criterion (r e : Prop) (p : Nat) :
    test «rabbi-akiva» r e p ∧ ¬test «rabbi-yishmael-b-elisha» r e p ↔ p=1 ∧ ¬e ∧ ¬r := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

theorem boundary (r e : Prop) :
    (∀ p, test «rabbi-yishmael-b-elisha» r e p ↔ test «rabbi-akiva» r e p) ↔ r ∨ e := by
  constructor
  · intro h
    have := h 1
    simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind
  · intro h p
    simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

end Talmud.DoorpostPluralArguments
