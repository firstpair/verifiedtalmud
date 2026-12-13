import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 1:1:16. Yoḥanan asks if the fourth year requires three years under orlah rather than merely some exposure.
MODEL: Compare necessary eligibility tests only. Preserve the hypothetical shorter reading without deciding the question.
-/
namespace Talmud.PartialOrlahTerm
open Catalog

def test (v : Person) (full : Prop) (years : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (full ∧ 3≤years ∨ ¬full ∧ 0<years)

theorem criterion (y : Nat) :
    test «rabbi-yochanan-b-napacha» False y ∧ ¬test «rabbi-yochanan-b-napacha» True y ↔ y=1 ∨ y=2 := by
  simp [test] at * <;> grind

theorem boundary (y k : Nat) (_h : test «rabbi-yochanan-b-napacha» False y) :
    (test «rabbi-yochanan-b-napacha» False (y+k) ↔ test «rabbi-yochanan-b-napacha» True (y+k)) ↔ 3-y≤k := by
  simp [test] at * <;> grind

end Talmud.PartialOrlahTerm
