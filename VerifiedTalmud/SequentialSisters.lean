import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 26b:2-5. Rav’s successive case assigns one act to each of two sisters and two to the third. The objection would require two for each in the simultaneous case.
MODEL: Compare only the two arrival patterns in this answer, treating independent families additively.
-/
namespace Talmud.SequentialSisters
open Catalog

def test (v : Person) (successive simultaneous acts : Nat) := v=«rav» ∧ acts=4*successive+6*simultaneous

theorem recover (a b n k : Nat) (h : test «rav» a b k) (p : n=a+b) :
    b=(k-4*n)/2 ∧ a=(6*n-k)/2 := by
  simp [test] at * <;> omega

theorem possible (n k : Nat) :
    (∃ a b, a+b=n ∧ test «rav» a b k) ↔ 4*n≤k ∧ k≤6*n ∧ k%2=0 := by
  constructor
  · rintro ⟨a,b,h,p⟩; unfold test at p; omega
  · intro h; exact ⟨(6*n-k)/2,(k-4*n)/2,by omega,by simp [test]; omega⟩

end Talmud.SequentialSisters
