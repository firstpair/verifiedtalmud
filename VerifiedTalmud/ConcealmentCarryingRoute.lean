import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 42b:21-22. Rava distinguishes a creeping animal from carrion in a body fold through the independent carrying route.
MODEL: Compare effective contact and carrying where the source supports it. The concealed case removes only contact.
-/
namespace Talmud.ConcealmentCarryingRoute
open Catalog

def test (v : Person) (c h m : Prop) := v=«rava» ∧ (¬h ∨ c ∧ m)

theorem criterion (h m : Prop) :
    test «rava» True h m ∧ ¬test «rava» False h m ↔ h ∧ m := by
  simp [test] at * <;> grind

theorem boundary (c m : Prop) :
    test «rava» c False m ∧ ¬test «rava» c True m ↔ ¬c ∨ ¬m := by
  simp [test] at * <;> grind

end Talmud.ConcealmentCarryingRoute
