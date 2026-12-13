import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 6:1:9. Rabbi Shmuel bar Sustrai asks about two grounds and the extension to a third for the other class.
MODEL: Treat the proposed counts as independent for arithmetic comparison only. Neither stacking nor its practical consequence is assumed.
-/
namespace Talmud.ExtraProhibitionCounts
open Catalog

def test (v : Person) (a b n : Nat) := v=«rabbi-shmuel-b-sustrai» ∧ (n=2*a+3*b)

theorem criterion (a b n : Nat) (q : test «rabbi-shmuel-b-sustrai» a b n) :
    n-2*(a+b)=b ∧ n≤3*(a+b) := by
  simp [test] at * <;> grind

theorem boundary (a b c d n : Nat) (q : test «rabbi-shmuel-b-sustrai» a b n) (h : test «rabbi-shmuel-b-sustrai» c d n) (k : a+b=c+d) :
    a=c ∧ b=d := by
  simp [test] at * <;> grind

end Talmud.ExtraProhibitionCounts
