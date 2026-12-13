import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Niddah 1:5:5. Reish Lakish transmits a thirty-day average in place of a personal interval that cannot be established.
MODEL: Compare elapsed day counts against the average and a hypothetical shorter personal period. No medical conclusions.
-/
namespace Talmud.AveragePeriodSubstitution
open Catalog

def test (v : Person) (elapsed personal : Nat) (average : Prop) := v=«rabbi-shimon-b-lakish» ∧ ((average ∧ 30≤elapsed) ∨ (¬average ∧ personal≤elapsed))

theorem criterion (e p : Nat) :
    test «rabbi-shimon-b-lakish» e p False ∧ ¬test «rabbi-shimon-b-lakish» e p True ↔ p≤e ∧ e<30 := by
  simp [test] at * <;> grind

theorem boundary (p : Nat) :
    (∀ e, test «rabbi-shimon-b-lakish» e p False ↔ test «rabbi-shimon-b-lakish» e p True) ↔ p=30 := by
  constructor
  · intro h
    have k := h p
    have q := h 30
    simp [test] at * <;> omega
  · intro h e
    simp [test,h]

end Talmud.AveragePeriodSubstitution
