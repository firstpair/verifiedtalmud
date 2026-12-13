import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 36a:3. Rabbi Elazar explains Rabbi Yehuda through two texts on leftovers, redirecting the redundant text to intent.
MODEL: Assume exactly one text suffices for literal leftovers and all remaining expressions are reassigned.
-/
namespace Talmud.RemainingVerses
open Catalog

def test (v : Person) (authority : Person) (texts redirected : Nat) := v=«rabbi-elazar-b-pedat» ∧ authority=«rabbi-yehudah-b-ilai» ∧ texts=1+redirected

theorem single (t r : Nat) (h : test «rabbi-elazar-b-pedat» «rabbi-yehudah-b-ilai» t r) :
    r=1 ↔ t=2 := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yehudah-b-ilai»] at * <;> omega

theorem extension (t r x y : Nat) (h : test «rabbi-elazar-b-pedat» «rabbi-yehudah-b-ilai» t r) (k : test «rabbi-elazar-b-pedat» «rabbi-yehudah-b-ilai» x y) :
    t-x=r-y ∧ (t=x ↔ r=y) := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yehudah-b-ilai»] at * <;> omega

end Talmud.RemainingVerses
