import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 29a:3-6. The analogy redirects an individual claim to distribution among fellow priests.
MODEL: Test exclusive retention against distribution granting another priest a positive share. Do not assume equal shares.
-/
namespace Talmud.PriestlyFieldReversal
open Catalog

def test (t x y : Nat) := x+y=t ∧ 0<y

theorem criterion (t x y : Nat) (h : test t x y) :
    x<t ∧ y=t-x := by
  simp [test] at * <;> grind

theorem boundary (t x : Nat) :
    (∃ y, test t x y) ↔ x<t := by
  constructor
  · rintro ⟨y,h⟩
    exact (criterion t x y h).1
  · intro h
    exact ⟨t-x,by unfold test <;> omega⟩

end Talmud.PriestlyFieldReversal
