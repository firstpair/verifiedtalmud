import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 50b:15. Rav Huna’s daffodil example calls for insertion, withdrawal and reinsertion in that order.
MODEL: Model an isolated sequence of three events before the Sabbath in distinct whole time slots. The later challenge is outside this example.
-/
namespace Talmud.DaffodilPreparationOrder
open Catalog

def test (v : Person) (first removed restored start : Nat) := v=«rav-huna» ∧ first<removed ∧ removed<restored ∧ restored<start

theorem criterion (f s : Nat) :
    (∃ r t, test «rav-huna» f r t s) ↔ f+3≤s := by
  constructor
  · rintro ⟨r,t,h⟩
    simp [test] at h <;> omega
  · intro h
    exact ⟨f+1,f+2,by simp [test] <;> omega⟩

theorem boundary (f r t : Nat) :
    test «rav-huna» f r t (f+3) ↔ r=f+1 ∧ t=f+2 := by
  simp [test] at * <;> grind

end Talmud.DaffodilPreparationOrder
