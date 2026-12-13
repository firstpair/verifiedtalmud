import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 6:5:2. Rabbi Abba suggests the defendant was already released on a demand during minority.
MODEL: Compare an earlier demand with first presentation after majority, measuring order only. The general minor-deposit argument remains distinct.
-/
namespace Talmud.PriorMinorDemand
open Catalog

def test (v : Person) (d m t : Nat) := v=«rabbi-abba» ∧ (d<m ∧ m≤t)

theorem criterion (d m t : Nat) (h : test «rabbi-abba» d m t) :
    d<t ∧ ¬test «rabbi-abba» t m t := by
  simp [test] at * <;> grind

theorem boundary (d m t k : Nat) (h : test «rabbi-abba» d m t) :
    test «rabbi-abba» (d+k) m t ↔ k<m-d := by
  simp [test] at * <;> grind

end Talmud.PriorMinorDemand
