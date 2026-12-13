import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 11a:12-13. Rav Pappa explains the two intercalation lengths as alternatives.
MODEL: Follow the translation of an ordinary month as twenty-nine days. Allow either choice independently in each intercalated year.
-/
namespace Talmud.OptionalIntercalation
open Catalog

def test (v : Person) (years full days : Nat) := v=«rav-pappa» ∧ full≤years ∧ days=29*years+full

theorem criterion (y d : Nat) :
    (∃ f, test «rav-pappa» y f d) ↔ 29*y≤d ∧ d≤30*y := by
  constructor
  · rintro ⟨f,_,x,y⟩
    omega
  · intro h
    exact ⟨d-29*y,rfl,by omega⟩

theorem boundary (y f d : Nat) (h : test «rav-pappa» y f d) :
    30*y-d=y-f ∧ d-29*y=f := by
  simp [test] at * <;> grind

end Talmud.OptionalIntercalation
