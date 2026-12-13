import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 4:3:3. Uncertainty about whether the blood spilled before or after incense can block both proposed continuations.
MODEL: For each possible chronology test whether repeating the collection is safe. The early case requires repetition and the late case precludes it as an additional entry.
-/
namespace Talmud.IncenseSpillDoubt
open Catalog

def test (e l r : Prop) := (e → r) ∧ (l → ¬r)

theorem criterion (e l : Prop) :
    ¬test e l True ∧ ¬test e l False ↔ e ∧ l := by
  simp [test] at * <;> grind

theorem boundary (e l r : Prop) (h : test e l r) :
    ¬test e l (¬r) ↔ e ∨ l := by
  simp [test] at * <;> grind

end Talmud.IncenseSpillDoubt
