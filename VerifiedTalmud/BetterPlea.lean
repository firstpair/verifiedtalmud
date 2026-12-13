import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 16a:10. Rabbi Elazar and Rabbi Yoḥanan give different monetary reconstructions in testing the better-claim argument.
MODEL: Fix a possible maximum of two hundred. Compare only the financial incentive, without deciding credibility.
-/
namespace Talmud.BetterPlea
open Catalog

def test (v : Person) (claim denial : Nat) := claim=(if v=«rabbi-elazar-b-pedat» then 100 else 200) ∧ claim=denial+100

theorem sameGap (a b c d : Nat) (h : test «rabbi-elazar-b-pedat» a b) (k : test «rabbi-yochanan-b-napacha» c d) :
    a-b=c-d ∧ a+100=c ∧ 200-a=100 ∧ 200-c=0 := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> omega

theorem opportunity (a b x : Nat) (h : test «rabbi-elazar-b-pedat» a b) (_p : x≤200) :
    a<x ↔ b+100<x := by
  simp [test] at *; omega

end Talmud.BetterPlea
