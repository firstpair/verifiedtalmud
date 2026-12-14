import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 9b:6-7. The Mishnah pairs Samson’s and Absalom’s conduct with corresponding outcomes.
MODEL: Restrict the comparison to eyes and hair respectively, excluding the additional numerical correspondences. Use a flag for an eye motif as opposed to hair in each half. Test whether the principle alone identifies the subject.
-/
namespace Talmud.CorrespondingMotifs
open Catalog

def test (v : Person) (a b : Prop) := (v=«samson» ∧ a ∧ b ∨ v=«absalom» ∧ ¬a ∧ ¬b)

theorem criterion (a b : Prop) :
    (test «samson» a b ∨ test «absalom» a b) ↔ (a ↔ b) := by
  simp [test,«samson»,«absalom»] at * <;> grind

theorem boundary (a b c d : Prop) (h : test «samson» a b) (q : test «absalom» c d) :
    ¬(test «samson» a d ∨ test «absalom» a d) ∧ ¬(test «samson» c b ∨ test «absalom» c b) := by
  simp [test,«samson»,«absalom»] at * <;> grind

end Talmud.CorrespondingMotifs
