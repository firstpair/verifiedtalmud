import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 10a:5. Ḥiyya bar Rav of Difti asks when Moses could study if all daylight were occupied by judgment, then mentions even one hour of true judgment.
MODEL: Use whole nonoverlapping hours of judgment and study, assuming true judgment and requiring at least one hour for each.
-/
namespace Talmud.MosesJudgmentStudy
open Catalog

def test (v : Person) (day judging study : Nat) := v=«moses» ∧ 1≤judging ∧ 1≤study ∧ judging+study≤day

theorem criterion (d j : Nat) :
    (∃ s, test «moses» d j s) ↔ 0<j ∧ j<d := by
  constructor
  · rintro ⟨s,h⟩
    simp [test] at h <;> omega
  · intro h
    exact ⟨1,by simp [test] <;> omega⟩

theorem boundary (d j s : Nat) (_h : test «moses» d j s) :
    s=d-1 ↔ j=1 ∧ j+s=d := by
  simp [test] at * <;> grind

end Talmud.MosesJudgmentStudy
