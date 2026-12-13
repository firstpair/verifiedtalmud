import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 35a:4. Rabbi’s sheepfold interpretation is refined from mere variety in size to persistence of an older crop as the younger arrives.
MODEL: Use inclusive endpoints and compare older fruit present through a date with the younger crop’s arrival.
-/
namespace Talmud.CohortOverlap
open Catalog

def test (v : Person) (last nextDate : Nat) := v=«rabi» ∧ nextDate≤last

theorem tolerance (a b n : Nat) (h : test «rabi» a b) :
    test «rabi» a (b+n) ↔ n≤a-b := by
  simp [test] at * <;> omega

theorem stagger (a b c : Nat) :
    (test «rabi» a b ∧ ¬test «rabi» a c) ↔ b≤a ∧ a<c := by
  simp [test] at * <;> omega

end Talmud.CohortOverlap
