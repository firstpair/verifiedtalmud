import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Rosh Hashanah 2:1:5. Rabbi Ammi and Rabbi Mattaniah are reported carrying on different indications of nightfall.
MODEL: Use the translation’s elapsed-time and moonlight readings as reported grounds only. The Aramaic expressions are compressed. No necessary criterion for every case is asserted.
-/
namespace Talmud.SabbathConclusionEvidence
open Catalog

def test (v : Person) (t m : Prop) := (v=«rabbi-ammi» ∧ t) ∨ (v=«rebbi-mattaniah» ∧ m)

theorem criterion (t m : Prop) :
    (test «rabbi-ammi» t m ↔ test «rebbi-mattaniah» t m) ↔ (t ↔ m) := by
  simp [test,«rabbi-ammi»,«rebbi-mattaniah»] at * <;> grind

theorem boundary (t m : Prop) (h : test «rabbi-ammi» t m ∨ test «rebbi-mattaniah» t m) :
    ¬(test «rabbi-ammi» t m ∧ test «rebbi-mattaniah» t m) ↔ (¬t ↔ m) := by
  simp [test,«rabbi-ammi»,«rebbi-mattaniah»] at * <;> grind

end Talmud.SabbathConclusionEvidence
