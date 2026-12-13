import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 2:5:5. Rabbi Yudan of Antordiyya asks about corral-to-corral transit through a courtyard.
MODEL: Assume the ordinary one-way rule for each adjoining pair. Test what would follow from treating transit as two independent transfers, without deciding the question.
-/
namespace Talmud.CorralTransitProblem
open Catalog

def test (v : Person) (a b c : Prop) := v=«rebbi-yudan-antordiyya» ∧ ((a → b ∧ c) ∧ ¬b ∧ c)

theorem criterion (a b c : Prop) (h : test «rebbi-yudan-antordiyya» a b c) :
    ¬a ∧ ¬test «rebbi-yudan-antordiyya» True b c := by
  simp [test] at * <;> grind

theorem boundary (b c : Prop) :
    test «rebbi-yudan-antordiyya» False b c ∧ ¬test «rebbi-yudan-antordiyya» False c b ↔ ¬b ∧ c := by
  simp [test] at * <;> grind

end Talmud.CorralTransitProblem
