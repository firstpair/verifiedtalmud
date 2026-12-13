import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 51b:16. Rav Yehuda declines to infer willingness from assistance under fear and distinguishes freely following after release.
MODEL: Compare the two kinds of assistance attributed to fear with the separate fact of freely returning. Model failure of the proposed inference from either assistance alone. Do not generalize about survivors.
-/
namespace Talmud.DepartureEvidenceDistinction
open Catalog

def test (v : Person) (a b d : Prop) := v=«rav-yehudah-b-yechezkel» ∧ ((a ∨ b) ∧ ¬d)

theorem criterion (a b d : Prop) :
    (test «rav-yehudah-b-yechezkel» a b d ∧ ¬test «rav-yehudah-b-yechezkel» False b d) ↔ a ∧ ¬b ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (a b d : Prop) (h : test «rav-yehudah-b-yechezkel» a b d) :
    (test «rav-yehudah-b-yechezkel» b a d ∧ ¬test «rav-yehudah-b-yechezkel» a b True) ∧ (test «rav-yehudah-b-yechezkel» False b d ∧ test «rav-yehudah-b-yechezkel» a False d ↔ a ∧ b) := by
  simp [test] at * <;> grind

end Talmud.DepartureEvidenceDistinction
