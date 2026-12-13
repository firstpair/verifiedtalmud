import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 45a:6-8. Rabban Gamliel the Elder assigns two thousand cubits in each direction to the stated classes.
MODEL: Use two equally entitled people on a common straight line. Test shared access between their starting points under the stated allowance only, before any broader exception.
-/
namespace Talmud.ReturnRadiusOverlap
open Catalog

def test (v : Person) (a x b : Nat) := v=«rabban-gamliel-hazaken-(i)» ∧ (a≤x ∧ x≤b ∧ x-a≤2000 ∧ b-x≤2000)

theorem criterion (a b : Nat) (h : a≤b) :
    (∃ x : Nat, test «rabban-gamliel-hazaken-(i)» a x b) ↔ b-a≤4000 := by
  simp [test] <;> constructor
  · rintro ⟨x,q⟩
    omega
  · intro q
    exact ⟨min b (a+2000),by omega⟩

theorem boundary (a x : Nat) (h : test «rabban-gamliel-hazaken-(i)» a x (a+4000)) :
    x-a=2000 ∧ a+4000-x=2000 := by
  simp [test] at * <;> grind

end Talmud.ReturnRadiusOverlap
