import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 92b:8-9. The challenge reassigns the permissive baraita and leaves Rabbi Meir’s Torah prohibition possible.
MODEL: The speaker variable selects a proposed attribution. The proposition means that Rabbi Meir forbids at Torah level. Customary avoidance is common to both readings.
-/
namespace Talmud.NerveFatCounterreading
open Catalog

def test (v : Person) (p a : Prop) := a ∧ (v=«rabbi-meir» ∧ ¬p ∨ v=«rabbi-yehudah-b-ilai» ∧ p)

theorem criterion (p a : Prop) :
    (test «rabbi-meir» p a ∨ test «rabbi-yehudah-b-ilai» p a) ↔ a := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (p a q : Prop) (h : test «rabbi-yehudah-b-ilai» p a) :
    test «rabbi-meir» q a ↔ ¬(p ↔ q) := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.NerveFatCounterreading
