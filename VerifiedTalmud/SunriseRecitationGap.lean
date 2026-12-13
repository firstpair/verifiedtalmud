import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 8b:22. Rabbi Shimon cites Rabbi Akiva on two recitations straddling sunrise.
MODEL: Model only strict placement about sunrise among otherwise eligible recitations. Use integral instants.
-/
namespace Talmud.SunriseRecitationGap
open Catalog

def test (v : Person) (teacher : Person) (first sun last : Nat) := v=«shimon-bar-yochai» ∧ teacher=«rabbi-akiva» ∧ first<sun ∧ sun<last

theorem criterion (f l : Nat) :
    (∃ s, test «shimon-bar-yochai» «rabbi-akiva» f s l) ↔ f+2≤l := by
  constructor
  · rintro ⟨s,h⟩
    simp [test,«shimon-bar-yochai»,«rabbi-akiva»] at h <;> omega
  · intro h
    exact ⟨f+1,by simp [test,«shimon-bar-yochai»,«rabbi-akiva»] <;> omega⟩

theorem boundary (f s l k : Nat) (h : test «shimon-bar-yochai» «rabbi-akiva» f s l) :
    test «shimon-bar-yochai» «rabbi-akiva» (f+k) s (l-k) ↔ k<min (s-f) (l-s) := by
  simp [test,«shimon-bar-yochai»,«rabbi-akiva»] at * <;> grind

end Talmud.SunriseRecitationGap
