import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 15a:23-24. Rabbi Yose the Galilean’s half payment undercuts a proposed omission.
MODEL: Aggregate equal-value units from ordinary and forewarned cases in half-units. No ruling on other opinions.
-/
namespace Talmud.HalfRansomAlternative
open Catalog

def test (v : Person) (ordinary warned due : Nat) := v=«rabbi-yose-hagelili» ∧ due=ordinary+2*warned

theorem bounds (a b d : Nat) (h : test «rabbi-yose-hagelili» a b d) :
    d-2*b=a ∧ 2*(a+b)-d=a := by
  simp [test] at * <;> omega

theorem identify (a b d x y : Nat) (h : test «rabbi-yose-hagelili» a b d) (k : test «rabbi-yose-hagelili» x y d) (t : a+b=x+y) :
    a=x ∧ b=y := by
  simp [test] at * <;> omega

end Talmud.HalfRansomAlternative
