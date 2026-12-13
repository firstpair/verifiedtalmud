import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 40a:19. Rabbi Yehuda counts three restrictive expressions in the verse.
MODEL: Track three distinct textual signals, without assigning later applications. A distribution records uses of each expression.
-/
namespace Talmud.ThreeExclusionsCases
open Catalog

def test (v : Person) (x y z : Nat) := v=«rabbi-yehudah-b-ilai» ∧ x+y+z=3

theorem balance (a b c : Nat) (h : test «rabbi-yehudah-b-ilai» a b c) :
    (a>0 ∧ b>0 ∧ c>0) ↔ a=1 ∧ b=1 ∧ c=1 := by
  simp [test] at * <;> omega

theorem duplicate (a b c : Nat) (h : test «rabbi-yehudah-b-ilai» a b c) :
    (a>1 ∨ b>1 ∨ c>1) ↔ a=0 ∨ b=0 ∨ c=0 := by
  simp [test] at * <;> omega

end Talmud.ThreeExclusionsCases
