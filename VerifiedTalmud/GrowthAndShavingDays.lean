import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 7:3:6. Resh Lakish’s explanation distinguishes days of growing hair from days leading to its removal.
MODEL: Assume no corpse impurity reset. Partition elapsed days into these two categories and add only growth to prior credit. Transmitter is blank.
-/
namespace Talmud.GrowthAndShavingDays
open Catalog

def test (v : Person) (a g s t c : Nat) := v=«rabbi-shimon-b-lakish» ∧ (t=g+s ∧ c=a+g)

theorem criterion (a g s t c : Nat) (q : test «rabbi-shimon-b-lakish» a g s t c) :
    c+s=a+t ∧ (c=a+t ↔ s=0) := by
  simp [test] at * <;> grind

theorem boundary (a g s t c : Nat) (q : test «rabbi-shimon-b-lakish» a g s t c) (n : Nat) :
    n≤c ↔ n+s≤a+t := by
  simp [test] at * <;> grind

end Talmud.GrowthAndShavingDays
