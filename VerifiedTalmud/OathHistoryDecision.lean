import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 77b:6-8. The narrative conditions Rabbi Yehoshua ben Levi’s return on whether he ever sought release from an oath.
MODEL: Split the past into two nonoverlapping periods and count requests. Test the narrative’s requirement to return only, not general oath law.
-/
namespace Talmud.OathHistoryDecision
open Catalog

def test (v : Person) (a b : Nat) := v=«rabbi-yehoshua-b-levi» ∧ (0<a+b)

theorem criterion (a b : Nat) :
    (test «rabbi-yehoshua-b-levi» a b ↔ test «rabbi-yehoshua-b-levi» b a) ∧ (¬test «rabbi-yehoshua-b-levi» a b ↔ a=0 ∧ b=0) := by
  simp [test] at * <;> omega

theorem boundary (a b k : Nat) (h : k≤a) :
    test «rabbi-yehoshua-b-levi» a b ∧ ¬test «rabbi-yehoshua-b-levi» (a-k) b ↔ 0<a ∧ k=a ∧ b=0 := by
  simp [test] at * <;> omega

end Talmud.OathHistoryDecision
