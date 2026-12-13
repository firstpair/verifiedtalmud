import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 3:1:20. Rabbi Yehuda permits stamping with a projecting seal and forbids stamping with a recessed one.
MODEL: Assume each impression reverses the relief and track the prohibited icon only.
-/
namespace Talmud.ImpressionRelief
open Catalog

def test (v : Person) (i p : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (¬i ∨ p)

theorem criterion (i p : Prop) :
    test «rabbi-yehudah-b-ilai» i p ∧ test «rabbi-yehudah-b-ilai» i (¬p) ↔ ¬i := by
  simp [test] at * <;> grind

theorem boundary (i p : Prop) :
    ¬test «rabbi-yehudah-b-ilai» i p ∧ test «rabbi-yehudah-b-ilai» i (¬p) ↔ i ∧ ¬p := by
  simp [test] at * <;> grind

end Talmud.ImpressionRelief
