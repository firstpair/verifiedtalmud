import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 56b:6. Rabbi Abbahu is asked about the apparent conflict between red organs and the disqualification of the hen.
MODEL: Use the Hebrew addressee for the exchange. Limit to the initial red and green comparison before any subsequent test. True denotes red, and the test records a disqualifying reversal.
-/
namespace Talmud.FireColorContrast
open Catalog

def test (v : Person) (r c : Prop) := v=«rabbi-abahu» ∧ (((r ∧ ¬c) ∨ (¬r ∧ c)))

theorem criterion (r c : Prop) :
    (test «rabbi-abahu» r c ↔ ¬test «rabbi-abahu» (¬r) c) ∧ (test «rabbi-abahu» r c ↔ test «rabbi-abahu» (¬r) (¬c)) := by
  simp [test] at * <;> grind

theorem boundary (r c d : Prop) :
    (test «rabbi-abahu» r c ↔ test «rabbi-abahu» r d) ↔ (c ↔ d) := by
  simp [test] at * <;> grind

end Talmud.FireColorContrast
