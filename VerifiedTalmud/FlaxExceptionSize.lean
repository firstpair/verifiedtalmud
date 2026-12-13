import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 26a:9. Rabbi Shimon ben Elazar excepts flax from the paired statements about three by three and sukkah roofing.
MODEL: For this size criterion assume an otherwise relevant rectangular textile with side lengths x and y in fingerbreadths. Test the stated flax exception to the three-by-three rule only, without inferring all roofing consequences.
-/
namespace Talmud.FlaxExceptionSize
open Catalog

def test (v : Person) (f : Prop) (x y : Nat) := v=«rabbi-shimon-b-elazar» ∧ (f ∧ 3≤x ∧ 3≤y)

theorem criterion (f : Prop) (x y : Nat) (q : test «rabbi-shimon-b-elazar» f x y) :
    test «rabbi-shimon-b-elazar» f y x ∧ 6≤x+y ∧ ¬test «rabbi-shimon-b-elazar» False x y := by
  simp [test] at * <;> grind

theorem boundary (x y k : Nat) :
    test «rabbi-shimon-b-elazar» True (x+k) (y+k) ↔ 3-min x y≤k := by
  simp [test] <;> omega

end Talmud.FlaxExceptionSize
