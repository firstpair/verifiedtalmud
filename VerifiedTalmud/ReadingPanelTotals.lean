import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 21a:11-12. The ordinary weekday readings require exactly three readers and New Moon or intermediate festival readings exactly four.
MODEL: Count separate services of these two types and reader assignments, permitting the same person to serve more than once.
-/
namespace Talmud.ReadingPanelTotals
open Catalog

def test (a b r : Nat) := r=3*a+4*b

theorem criterion (a b r : Nat) (h : test a b r) :
    r-3*(a+b)=b ∧ 4*(a+b)-r=a := by
  simp [test] at * <;> grind

theorem boundary (n r : Nat) :
    (∃ a b : Nat, a+b=n ∧ test a b r) ↔ 3*n≤r ∧ r≤4*n := by
  simp [test] <;> constructor
  · rintro ⟨a,b,h⟩
    omega
  · intro h
    exact ⟨4*n-r,r-3*n,by omega⟩

end Talmud.ReadingPanelTotals
