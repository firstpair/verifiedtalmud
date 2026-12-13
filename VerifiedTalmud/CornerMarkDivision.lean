import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 71a:18-19. Rabbi Elazar son of Rabbi Shimon locates the mark at a corner across two stones on two walls.
MODEL: Fix the stated width and minimum length. Split the two-gris length into positive whole gris portions on opposite sides, an extra discretization, not a claim that unequal fractional portions are invalid.
-/
namespace Talmud.CornerMarkDivision
open Catalog

def test (v : Person) (a b : Nat) := v=«rabbi-elazar-b-shimon» ∧ (0<a ∧ 0<b ∧ a+b=2)

theorem criterion (a b : Nat) :
    test «rabbi-elazar-b-shimon» a b ↔ a=1 ∧ b=1 := by
  simp [test] at * <;> grind

theorem boundary (a b k : Nat) (h : test «rabbi-elazar-b-shimon» a b) :
    test «rabbi-elazar-b-shimon» (a+k) (b-k) ↔ k=0 := by
  simp [test] at * <;> grind

end Talmud.CornerMarkDivision
