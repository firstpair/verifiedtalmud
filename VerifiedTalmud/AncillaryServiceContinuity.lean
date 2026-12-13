import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 2:1:11. The bracketed account contrasts Rabbi’s day-to-night service with Rabbi Elazar son of Rabbi Shimon’s extended continuity.
MODEL: Count days touched, not elapsed hours. Compare only express coverage, one day including its following night versus through three days, assuming original sanctification and excluding a new service. No contrary ruling is inferred beyond either report.
-/
namespace Talmud.AncillaryServiceContinuity
open Catalog

def test (v : Person) (b : Prop) (n : Nat) := ¬b ∧ 1≤n ∧ (v=«rabi» ∧ n=1 ∨ v=«rabbi-elazar-b-shimon» ∧ n≤3)

theorem criterion (b : Prop) (n : Nat) :
    test «rabbi-elazar-b-shimon» b n ∧ ¬test «rabi» b n ↔ ¬b ∧ (n=2 ∨ n=3) := by
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> grind

theorem boundary (b : Prop) (n : Nat) (q : test «rabbi-elazar-b-shimon» b n) :
    ¬test «rabbi-elazar-b-shimon» b (n+1) ↔ n=3 := by
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> grind

end Talmud.AncillaryServiceContinuity
