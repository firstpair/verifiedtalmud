import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 28a:5. Rabbi Judah HaNasi contrasts majority of one with majority of both.
MODEL: Use two equal-sized abstract measures and strict majorities. Compare the numerical criteria only.
-/
namespace Talmud.MajorityPair
open Catalog

def test (v : Person) (both : Prop) (size x y : Nat) := v=«rabi» ∧ ((size<2*x ∧ size<2*y) ∨ (¬both ∧ (size<2*x ∨ size<2*y)))

theorem gap (n x y : Nat) :
    (test «rabi» False n x y ∧ ¬test «rabi» True n x y) ↔ 2*min x y≤n ∧ n<2*max x y := by
  simp [test] at * <;> omega

theorem sum (n x y : Nat) (h : test «rabi» True n x y) :
    n<x+y := by
  simp [test] at * <;> omega

end Talmud.MajorityPair
