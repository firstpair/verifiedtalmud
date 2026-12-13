import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 99a:5-7. Rabbi Eliezer uses forty years and Rabbi uses the solar count of 365 in alternative interpretations.
MODEL: Treat the durations as half-open intervals from an arbitrary common origin. Do not date a future event or identify the intervening Rabbi Dosa further.
-/
namespace Talmud.AfflictionEraDurations
open Catalog

def test (v : Person) (s t : Nat) := s≤t ∧ (v=«rabbi-eliezer-b-hyrcanus» ∧ t<s+40 ∨ v=«rabi» ∧ t<s+365)

theorem criterion (s t : Nat) :
    test «rabi» s t ∧ ¬test «rabbi-eliezer-b-hyrcanus» s t ↔ s+40≤t ∧ t<s+365 := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabi»] at * <;> grind

theorem boundary (s t k : Nat) (q : test «rabbi-eliezer-b-hyrcanus» s t) :
    test «rabi» s (t+325) ∧ (¬test «rabi» s (t+k) ↔ s+365≤t+k) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabi»] at * <;> grind

end Talmud.AfflictionEraDurations
