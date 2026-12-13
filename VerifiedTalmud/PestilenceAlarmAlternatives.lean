import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 22b:12-13. Shimon the Timnite and Rabbi Akiva anchor the contrast in the question about pestilence.
MODEL: Compare the reported permissive and prohibitive poles as possible fits for a Sabbath and weekday policy. The baraita extends the permissive side to weekdays. A weekday-only policy is the intermediate possibility.
-/
namespace Talmud.PestilenceAlarmAlternatives
open Catalog

def test (v : Person) (s d : Prop) := v=«shimon-hatimni» ∧ s ∧ d ∨ v=«rabbi-akiva» ∧ ¬s ∧ ¬d

theorem criterion (s d : Prop) :
    (test «shimon-hatimni» s d ∨ test «rabbi-akiva» s d) ↔ (s ↔ d) := by
  simp [test,«shimon-hatimni»,«rabbi-akiva»] at * <;> grind

theorem boundary (s d : Prop) (q : s → d) :
    ¬test «shimon-hatimni» s d ∧ ¬test «rabbi-akiva» s d ↔ ¬s ∧ d := by
  simp [test,«shimon-hatimni»,«rabbi-akiva»] at * <;> grind

end Talmud.PestilenceAlarmAlternatives
