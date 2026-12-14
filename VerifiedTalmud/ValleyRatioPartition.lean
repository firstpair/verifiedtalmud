import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 57a:23. Rabbi Eliezer the Great describes two streams and the Sages estimate a two-to-one composition.
MODEL: Interpret the estimate as an exact aggregate ratio in arbitrary units. Do not require the same proportions in each stream.
-/
namespace Talmud.ValleyRatioPartition
open Catalog

def test (v : Person) (a b c d : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ (a+b=2*(c+d))

theorem criterion (a b c d : Nat) (h : test «rabbi-eliezer-b-hyrcanus» a b c d) :
    (a<2*c ↔ 2*d<b) ∧ (a=2*c ↔ b=2*d) := by
  simp [test] at * <;> grind

theorem boundary (a b c d : Nat) (h : test «rabbi-eliezer-b-hyrcanus» a b c d) :
    a+b+c+d=3*(c+d) ∧ (a+b)%2=0 := by
  simp [test] at * <;> omega

end Talmud.ValleyRatioPartition
