import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 62a:1-2. Rabbi Akiva and Ben Azzai report learning the same three practices in successive encounters.
MODEL: Count distinct practices transmitted and shared across the reports, separating repeated observation from independent content.
-/
namespace Talmud.RepeatedLessonReports
open Catalog

def test (v : Person) (shared distinctOnly : Nat) := (v=«rabbi-akiva» ∨ v=«shimon-b-azzai») ∧ shared+distinctOnly=3

theorem criterion (s a b : Nat) (h : test «rabbi-akiva» s a) (k : test «shimon-b-azzai» s b) :
    s+a+b=6-s ∧ a=b := by
  simp [test,«rabbi-akiva»,«shimon-b-azzai»] at * <;> grind

theorem boundary (s a b : Nat) (h : test «rabbi-akiva» s a) (k : test «shimon-b-azzai» s b) :
    s+a+b=3 ↔ s=3 := by
  simp [test,«rabbi-akiva»,«shimon-b-azzai»] at * <;> grind

end Talmud.RepeatedLessonReports
