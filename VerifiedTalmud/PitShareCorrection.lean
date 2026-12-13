import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 3:1:5. Rabbi Nathan’s split between ox and pit is followed by a correction to the tame case.
MODEL: Compare the corrected three quarters with the printed English two thirds for the first share, keeping one quarter for the pit. Use losses divisible by twelve and retain the equal split for the warned ox.
-/
namespace Talmud.PitShareCorrection
open Catalog

def test (v : Person) (t : Prop) (d o p : Nat) := v=«rabbi-natan-habavli» ∧ (12 ∣ d ∧ (t ∧ 4*o=3*d ∧ 4*p=d ∨ ¬t ∧ 2*o=d ∧ 2*p=d))

theorem criterion (t : Prop) (d o p : Nat) (h : test «rabbi-natan-habavli» t d o p) :
    o+p=d ∧ (o>p ↔ t ∧ 0<d) := by
  simp [test] at * <;> grind

theorem boundary (d o p : Nat) (h : test «rabbi-natan-habavli» True d o p) :
    d-(2*(d/3)+p)=d/12 ∧ o-2*(d/3)=d/12 := by
  simp [test] at * <;> grind

end Talmud.PitShareCorrection
