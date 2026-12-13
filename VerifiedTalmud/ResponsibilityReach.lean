import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 54b:20. Rav and colleagues distinguish household, town and wider responsibility by capacity to protest.
MODEL: Model nested circles with an ordered reach and an actual protest extending through a possibly smaller circle. Screen only for omitted protest.
-/
namespace Talmud.ResponsibilityReach
open Catalog

def test (v : Person) (reach acted circle : Nat) := v=«rav» ∧ acted<circle ∧ circle≤reach

theorem criterion (r a : Nat) :
    (∃ c, test «rav» r a c) ↔ a<r := by
  constructor
  · rintro ⟨c,_,x,y⟩
    omega
  · intro h
    exact ⟨r,rfl,by omega⟩

theorem boundary (r a c k : Nat) (h : test «rav» r a c) :
    ¬test «rav» r (a+k) c ↔ c-a≤k := by
  simp [test] at * <;> grind

end Talmud.ResponsibilityReach
