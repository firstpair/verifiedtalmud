import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 38b:13. Yoḥanan limits the response instruction, invoking the possibility that an answer reinforces dissent.
MODEL: Compare the broad and restricted audiences for instruction alone. Count questions one by one with fixed audience categories. Leave the abbreviated earlier name unresolved.
-/
namespace Talmud.ResponseScopeQualification
open Catalog

def test (v : Person) (restricted : Prop) (outside inside replies : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (restricted ∧ replies=outside ∨ ¬restricted ∧ replies=outside+inside)

theorem criterion (o i x y : Nat) (_h : test «rabbi-yochanan-b-napacha» False o i x) (_k : test «rabbi-yochanan-b-napacha» True o i y) :
    x-y=i ∧ y≤x := by
  simp [test] at * <;> grind

theorem boundary (o i x y : Nat) (_h : test «rabbi-yochanan-b-napacha» False o i x) (_k : test «rabbi-yochanan-b-napacha» True o i y) :
    x=2*y ↔ o=i := by
  simp [test] at * <;> grind

end Talmud.ResponseScopeQualification
