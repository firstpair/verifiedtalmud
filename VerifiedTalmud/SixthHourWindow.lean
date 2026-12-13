import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 63b:12-13. Yose and Yehuda contrast the sixth hour with the entire expected day in the recurring twentieth-day example.
MODEL: Count twelve daylight hours from one through twelve. Focus on the stated case with no observed flow.
-/
namespace Talmud.SixthHourWindow
open Catalog

def test (v : Person) (hour : Nat) := v=«rabbi-yose-b-chalafta» ∧ hour=6 ∨ v=«rabbi-yehudah-b-ilai» ∧ 1≤hour ∧ hour≤12

theorem criterion (h : Nat) :
    test «rabbi-yehudah-b-ilai» h ∧ ¬test «rabbi-yose-b-chalafta» h ↔ 1≤h ∧ h≤5 ∨ 7≤h ∧ h≤12 := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (h k : Nat) (_h : test «rabbi-yose-b-chalafta» h) :
    test «rabbi-yehudah-b-ilai» (h-k) ∧ test «rabbi-yehudah-b-ilai» (h+k) ↔ k≤5 := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.SixthHourWindow
