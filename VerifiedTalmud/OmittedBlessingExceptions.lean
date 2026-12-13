import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 5:3:5. Joshua ben Levi is cited for retaining the leader after two or three omissions. A competing teaching singles out three blessings.
MODEL: Restrict comparisons to two or three omissions. Count distinct exceptional blessings among them.
-/
namespace Talmud.OmittedBlessingExceptions
open Catalog

def test (v : Person) (exceptionRule : Prop) (missed special : Nat) := v=«rabbi-yehoshua-b-levi» ∧ 2≤missed ∧ missed≤3 ∧ special≤missed ∧ (exceptionRule → special=0)

theorem criterion (m s : Nat) (_h : test «rabbi-yehoshua-b-levi» False m s) :
    ¬test «rabbi-yehoshua-b-levi» True m s ↔ 1≤s := by
  simp [test] at * <;> grind

theorem boundary (m s : Nat) :
    test «rabbi-yehoshua-b-levi» True m s ∧ test «rabbi-yehoshua-b-levi» True (m+1) s ↔ m=2 ∧ s=0 := by
  simp [test] at * <;> grind

end Talmud.OmittedBlessingExceptions
