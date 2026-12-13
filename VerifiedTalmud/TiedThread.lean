import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 2:2:1-2. Rav Huna distinguishes a spontaneously attached thread from one deliberately tied. The latter incurs full rather than half damages.
MODEL: Add independent damages in half units without rounding. Compare mixed portfolios by total damage and deliberate share.
-/
namespace Talmud.TiedThread
open Catalog

def test (v : Person) (deliberate accidental : Nat) := deliberate+accidental+(if v=«rav-huna» then deliberate else 0)

theorem ordering (a b c d : Nat) (h : a+b=c+d) :
    test «rav-huna» a b<test «rav-huna» c d ↔ a<c := by
  simp [test] at * <;> omega

theorem reconstruct (a b c d : Nat) (h : a+b=c+d) (k : test «rav-huna» a b=test «rav-huna» c d) :
    a=c ∧ b=d := by
  simp [test] at * <;> omega

end Talmud.TiedThread
