import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 9a:11-13. Rabbi Meir ties the explanation to nursing while Rabbi Yose points to twenty-four months of recovery.
MODEL: Compare the proposed explanatory periods from birth using elapsed months and a fixed nursing duration.
-/
namespace Talmud.NursingRecoveryClock
open Catalog

def test (v : Person) (n t : Nat) := v=«rabbi-meir» ∧ t<n ∨ v=«rabbi-yose-b-chalafta» ∧ t<24

theorem criterion (n t : Nat) :
    test «rabbi-meir» n t ∧ ¬test «rabbi-yose-b-chalafta» n t ↔ 24≤t ∧ t<n := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (n : Nat) :
    (∀ t, test «rabbi-meir» n t ↔ test «rabbi-yose-b-chalafta» n t) ↔ n=24 := by
  constructor
  · intro h
    have a:=h 24
    have b:=h n
    simp [test, «rabbi-meir», «rabbi-yose-b-chalafta»] at a b <;> omega
  · rintro rfl t
    simp [test, «rabbi-meir», «rabbi-yose-b-chalafta»]

end Talmud.NursingRecoveryClock
