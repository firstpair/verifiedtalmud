import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 9:13:6. Ḥiyya bar Abba describes five one-seah outputs from a seah of Arbel grain and later less than one for one.
MODEL: Scale comparable batches in reported volume units only. The figures do not measure mass.
-/
namespace Talmud.ArbelYieldReport
open Catalog

def test (v : Person) (input old current : Nat) := v=«rabbi-chiyya-b-abba» ∧ old=5*input ∧ current<input

theorem criterion (i o c : Nat) (h : test «rabbi-chiyya-b-abba» i o c) :
    4*i<o-c ∧ 5*c<o := by
  simp [test] at * <;> grind

theorem boundary (i o c x y : Nat) (h : test «rabbi-chiyya-b-abba» i o c) (k : test «rabbi-chiyya-b-abba» x (5*x) y) :
    test «rabbi-chiyya-b-abba» (i+x) (o+5*x) (c+y) := by
  simp [test] at * <;> grind

end Talmud.ArbelYieldReport
