import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 81b:21. Yehuda’s stipulation allows accumulation during thirty days for the stated season.
MODEL: Count the first authorized day as day one and assume no interruption within the period.
-/
namespace Talmud.ManureSeasonWindow
open Catalog

def test (v : Person) (start day : Nat) := v=«rabbi-yehudah-b-ilai» ∧ start≤day ∧ day<start+30

theorem criterion (s d n : Nat) (_h : test «rabbi-yehudah-b-ilai» s d) :
    test «rabbi-yehudah-b-ilai» s (d+n) ↔ n<30-(d-s) := by
  simp [test] at * <;> grind

theorem boundary (s a : Nat) :
    test «rabbi-yehudah-b-ilai» s a ∧ test «rabbi-yehudah-b-ilai» s (a+29) ↔ s=a := by
  simp [test] at * <;> grind

end Talmud.ManureSeasonWindow
