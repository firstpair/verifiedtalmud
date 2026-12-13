import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 52a:20. Abba Yose ben Dostai assigns two handfuls per day and the Rabbis split one.
MODEL: Count half-handful units for complete days. Compare both stock constraints without assuming partial-day use.
-/
namespace Talmud.IncenseHalves
open Catalog

def test (v : Person) (days stock : Nat) := v=«abba-yose-b-dostai» ∧ 4*days≤stock

theorem interval (d n : Nat) :
    2*d≤n ∧ ¬test «abba-yose-b-dostai» d n ↔ n/4<d ∧ d≤n/2 := by
  simp [test] at * <;> omega

theorem unused (n : Nat) :
    test «abba-yose-b-dostai» (n/4) n ∧ ¬test «abba-yose-b-dostai» (n/4+1) n ∧ n-4*(n/4)≤3 := by
  simp [test] at * <;> omega

end Talmud.IncenseHalves
