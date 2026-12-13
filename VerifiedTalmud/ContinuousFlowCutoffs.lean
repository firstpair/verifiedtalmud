import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 35b:13-17. Rav changes legal status at the calendar boundary. Levi retains the prior status in a continuous flow.
MODEL: Compare a single uninterrupted interval across either transition. Earlier pure is false at the first cutoff and true at the second. Levi denotes Rav’s colleague.
-/
namespace Talmud.ContinuousFlowCutoffs
open Catalog

def test (v : Person) (prior : Prop) (cut day : Nat) := (v=«rav» ∧ ((day≤cut ∧ prior) ∨ (day>cut ∧ ¬prior))) ∨ (v=«levi-b-sisi» ∧ prior)

theorem criterion (p : Prop) (c d : Nat) :
    (test «rav» p c d ↔ test «levi-b-sisi» p c d) ↔ d≤c := by
  simp [test,«rav»,«levi-b-sisi»] at * <;> grind

theorem boundary (c d : Nat) :
    (test «rav» False c d ∧ ¬test «levi-b-sisi» False c d) ↔ (test «levi-b-sisi» True c d ∧ ¬test «rav» True c d) := by
  simp [test,«rav»,«levi-b-sisi»] at * <;> grind

end Talmud.ContinuousFlowCutoffs
