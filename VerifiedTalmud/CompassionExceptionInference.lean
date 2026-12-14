import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 72b:2. Rav’s exceptional trust rests on known compassion rather than generic righteousness.
MODEL: Model the rejected argument from righteousness as blocked by the reported conduct. Compare the independent personal knowledge of compassion. This concerns the grounds for trust alone.
-/
namespace Talmud.CompassionExceptionInference
open Catalog

def test (v : Person) (r b c : Prop) := v=«rav» ∧ (c ∨ r ∧ ¬b)

theorem criterion (r c : Prop) :
    test «rav» r True c ∧ ¬test «rav» r True False ↔ c := by
  simp [test] at * <;> grind

theorem boundary (r c : Prop) :
    test «rav» r False c ∧ ¬test «rav» r True c ↔ r ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.CompassionExceptionInference
