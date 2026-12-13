import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 25a:10-12. Rav Naḥman bar Yitzḥak distinguishes four gatherings from the number of draws.
MODEL: Assign the thirteen tasks of the second gathering individual draws hypothetically. Give each other gathering at least one. This tests the objection without deciding the actual custom.
-/
namespace Talmud.LotterySessions
open Catalog

def test (v : Person) (a b c total : Nat) := v=«rav-nahman-b-yitzhak» ∧ 0<a ∧ 0<b ∧ 0<c ∧ total=a+13+b+c

theorem lowerBound (n : Nat) :
    (∃ a b c, test «rav-nahman-b-yitzhak» a b c n) ↔ 16≤n := by
  constructor
  · rintro ⟨a,b,c,h⟩; unfold test at h; omega
  · intro h; exact ⟨1,1,n-15,by simp [test]; omega⟩

theorem tight (a b c n : Nat) (h : test «rav-nahman-b-yitzhak» a b c n) :
    n=16 ↔ a=1 ∧ b=1 ∧ c=1 := by
  simp [test] at * <;> omega

end Talmud.LotterySessions
