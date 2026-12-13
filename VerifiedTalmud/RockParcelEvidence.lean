import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 3:7:6. Rabbi Eliezer’s rock-and-amphora case supports separated acquisition if the deathbed exception does not explain the result.
MODEL: Assume the separation at issue. Let s allow ordinary transfer at a distance, d emergency dispensation, e the treatment of a deathbed transfer as ordinary. Preserve the distinction between validation of the example and extension to others.
-/
namespace Talmud.RockParcelEvidence
open Catalog

def test (v : Person) (s d e : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ (s ∨ d ∧ ¬e)

theorem criterion (d e : Prop) :
    test «rabbi-eliezer-b-hyrcanus» True d e ∧ test «rabbi-eliezer-b-hyrcanus» False d e ↔ d ∧ ¬e := by
  simp [test] at * <;> grind

theorem boundary (s d : Prop) :
    test «rabbi-eliezer-b-hyrcanus» s d False ∧ ¬test «rabbi-eliezer-b-hyrcanus» s d True ↔ ¬s ∧ d := by
  simp [test] at * <;> grind

end Talmud.RockParcelEvidence
