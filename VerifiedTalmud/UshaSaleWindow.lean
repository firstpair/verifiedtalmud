import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 50a:11. Rabbi Yose bar Hanina attributes to Usha the husband’s recovery from purchasers following the wife’s death.
MODEL: Track only this ground for repossessing usufruct property sold while both spouses lived. Assume the sale was completed, order events discretely and let the wife die before her husband.
-/
namespace Talmud.UshaSaleWindow
open Catalog

def test (v : Person) (s a b : Nat) := v=«rabbi-yose-b-chanina» ∧ (s<a ∧ a<b)

theorem criterion (s a b : Nat) (h : test «rabbi-yose-b-chanina» s a b) :
    s+2≤b ∧ b-s=(a-s)+(b-a) := by
  simp [test] at * <;> grind

theorem boundary (s a b k : Nat) (h : test «rabbi-yose-b-chanina» s a b) :
    test «rabbi-yose-b-chanina» s (a+k) b ↔ k<b-a := by
  simp [test] at * <;> grind

end Talmud.UshaSaleWindow
