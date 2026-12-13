import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 135b:13. Rabban Shimon ben Gamliel cites thirty days in one case and eight in the other.
MODEL: Compare the two textual sufficiency thresholds on a day-count scale. Do not infer the converse or biological viability.
-/
namespace Talmud.ViabilityDurations
open Catalog

def test (v : Person) (human : Prop) (days : Nat) := v=«rabban-shimon-b-gamliel-(ii)» ∧ ((human ∧ 30≤days) ∨ (¬human ∧ 8≤days))

theorem interval (d : Nat) :
    (test «rabban-shimon-b-gamliel-(ii)» False d ∧ ¬test «rabban-shimon-b-gamliel-(ii)» True d) ↔ 8≤d ∧ d≤29 := by
  simp [test] at * <;> omega

theorem translate (d : Nat) :
    test «rabban-shimon-b-gamliel-(ii)» False d ↔ test «rabban-shimon-b-gamliel-(ii)» True (d+22) := by
  simp [test] at * <;> omega

end Talmud.ViabilityDurations
