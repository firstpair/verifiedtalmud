import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 101a:12. The first tanna counts Elders once and Rabbi Yehuda twice, each adding one to avoid a tied court.
MODEL: Count two judges per plural and an extra judge. Model votes as a complete binary partition.
-/
namespace Talmud.ElderPairs
open Catalog

def test (v : Person) (extra : Bool) := 2+(if v=«rabbi-yehudah-b-ilai» then 2 else 0)+(if extra then 1 else 0)

theorem decisive (a b : Nat) (h : a+b=test «rabbi-yehudah-b-ilai» true) :
    a≠b := by
  simp [test] at * <;> omega

theorem minimal (a b : Nat) (h : a+b=test «rabbi-yehudah-b-ilai» true) (k : b<a) :
    3≤a ∧ (a=3 ↔ b=2) := by
  simp [test] at * <;> omega

end Talmud.ElderPairs
