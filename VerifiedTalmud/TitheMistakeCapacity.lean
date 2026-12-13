import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 60b:5-6. Rabbi Elazar son of Rabbi Shimon combines the substitution account of mistaken tithe with a ban on repeated substitution.
MODEL: Fix the stated misnaming of ten and eleven. Compare silence at nine with having already used the one permitted substitution. Model proposed recognition of the eleventh, not the ordinary tithe.
-/
namespace Talmud.TitheMistakeCapacity
open Catalog

def test (v : Person) (n : Prop) (a b : Nat) := v=«rabbi-elazar-b-shimon» ∧ ((n ↔ a=0) ∧ (¬n → a=1) ∧ b=1 ∧ a+b≤1)

theorem criterion (n : Prop) (a b : Nat) :
    test «rabbi-elazar-b-shimon» n a b ↔ n ∧ a=0 ∧ b=1 := by
  simp [test] at * <;> grind

theorem boundary (n : Prop) (a b k : Nat) (h : test «rabbi-elazar-b-shimon» n a b) :
    (a+b+k≤1 ↔ k=0) ∧ ¬test «rabbi-elazar-b-shimon» (¬n) b a := by
  simp [test] at * <;> grind

end Talmud.TitheMistakeCapacity
