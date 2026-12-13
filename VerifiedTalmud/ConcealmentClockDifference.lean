import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 12a:17-18. Moses could be concealed for three months because the Egyptian count began three months late.
MODEL: Use a common gestation duration g and month indices p for the actual start and r for remarriage. The birth is b and the expected date e.
-/
namespace Talmud.ConcealmentClockDifference
open Catalog

def test (v : Person) (p r g b e : Nat) := v=«moses» ∧ (r=p+3 ∧ b=p+g ∧ e=r+g)

theorem criterion (p r g b e : Nat) (h : test «moses» p r g b e) :
    b+3=e ∧ e-b=r-p := by
  simp [test] at * <;> grind

theorem boundary (p r g b e t : Nat) (h : test «moses» p r g b e) (q : b≤t) :
    t<e ↔ t-b=0 ∨ t-b=1 ∨ t-b=2 := by
  simp [test] at * <;> omega

end Talmud.ConcealmentClockDifference
