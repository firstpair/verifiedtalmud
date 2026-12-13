import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 31b:8-10. Rabbi Shimon’s students ask about the seven and fourteen day intervals in the narrative.
MODEL: Aggregate nonoverlapping intervals only. No claim about the social assumptions of the narrative.
-/
namespace Talmud.PairedIntervals
open Catalog

def test (v : Person) (short long : Nat) := if v=«shimon-bar-yochai» then 7*short+14*long else 0

theorem equivalence (a b c d : Nat) :
    test «shimon-bar-yochai» a b=test «shimon-bar-yochai» c d ↔ a+2*b=c+2*d := by
  simp [test] at * <;> omega

theorem recover (a b c d : Nat) (h : a+b=c+d) (k : test «shimon-bar-yochai» a b=test «shimon-bar-yochai» c d) :
    a=c ∧ b=d := by
  simp [test] at * <;> omega

end Talmud.PairedIntervals
