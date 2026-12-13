import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 3a:10. Rabbi Yehoshua ben Levi cites eight additional letters as evidence for clean speech.
MODEL: Use a length-budget comparison of short wording n and expanded wording n plus eight, not a claim that a fixed allowance governs other passages.
-/
namespace Talmud.EuphemismEightLetters
open Catalog

def test (v : Person) (u : Prop) (n b : Nat) := v=«rabbi-yehoshua-b-levi» ∧ (n≤b ∧ (u → n+8≤b))

theorem criterion (n b : Nat) :
    test «rabbi-yehoshua-b-levi» False n b ∧ ¬test «rabbi-yehoshua-b-levi» True n b ↔ n≤b ∧ b-n<8 := by
  simp [test] at * <;> grind

theorem boundary (n b k : Nat) (h : test «rabbi-yehoshua-b-levi» False n b) :
    test «rabbi-yehoshua-b-levi» True n (b+k) ↔ 8-(b-n)≤k := by
  simp [test] at * <;> omega

end Talmud.EuphemismEightLetters
