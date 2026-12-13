import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 6b:30-32. Joshua ben Levi counts five voices and the response places an apparent excess earlier.
MODEL: Partition textual occurrences into prior and at-giving voices, assuming distinct occurrences within each class.
-/
namespace Talmud.RevelationVoiceBalance
open Catalog

def test (v : Person) (total prior : Nat) := v=«rabbi-yehoshua-b-levi» ∧ total=prior+5

theorem criterion (t p q : Nat) (_h : test «rabbi-yehoshua-b-levi» t p) :
    test «rabbi-yehoshua-b-levi» (t+q) p ↔ q=0 := by
  simp [test] at * <;> grind

theorem boundary (t p q r : Nat) (_h : test «rabbi-yehoshua-b-levi» t p) :
    test «rabbi-yehoshua-b-levi» (t+q) (p+r) ↔ q=r := by
  simp [test] at * <;> grind

end Talmud.RevelationVoiceBalance
