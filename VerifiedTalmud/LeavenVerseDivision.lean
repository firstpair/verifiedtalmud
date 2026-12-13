import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 3:1:9. Rabbi Yoshiah derives feeder inclusion after assigning the benefit prohibition elsewhere.
MODEL: Test the need for a dedicated feeder text when benefit already has support and an alternative inference from the lighter case may be available.
-/
namespace Talmud.LeavenVerseDivision
open Catalog

def test (v : Person) (b f : Prop) := v=«rabbi-yoshiah» ∧ (b ∧ ¬f)

theorem criterion (b f : Prop) :
    test «rabbi-yoshiah» b f ∨ test «rabbi-yoshiah» f b ↔ (b ↔ ¬f) := by
  simp [test] at * <;> grind

theorem boundary (b f k : Prop) (q : test «rabbi-yoshiah» b f) :
    test «rabbi-yoshiah» b (f ∨ k) ↔ ¬k := by
  simp [test] at * <;> grind

end Talmud.LeavenVerseDivision
