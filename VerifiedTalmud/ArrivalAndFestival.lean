import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sukkah 5:1:6. The narrative contrasts an expected ten days with an actual five.
MODEL: Compare the two timelines of the account, following the repeated Hebrew five-day figure. Do not infer intent from coincidence of public observances.
-/
namespace Talmud.ArrivalAndFestival
open Catalog

def test (s t : Nat) := s+5≤t ∧ t<s+10

theorem criterion (s t : Nat) :
    test s t ↔ s≤t ∧ 5≤t-s ∧ t-s<10 := by
  simp [test] at * <;> grind

theorem boundary (s t u : Nat) (a : test s t) (b : test s u) :
    t<u+5 ∧ u<t+5 ∧ ¬test s (t+5) := by
  simp [test] at * <;> grind

end Talmud.ArrivalAndFestival
