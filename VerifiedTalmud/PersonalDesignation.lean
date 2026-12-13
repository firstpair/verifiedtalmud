import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 41b:14. Rabbi Yoḥanan raises an outstanding liability. Rabbi Abbahu supplies the personal formulation.
MODEL: Contrast the liability screen with the narrower case using the word my. Do not infer a final verdict on unspecified wording.
-/
namespace Talmud.PersonalDesignation
open Catalog

def test (v : Person) (due paid : Nat) (personal : Prop) := paid<due ∧ (v=«rabbi-yochanan-b-napacha» ∨ (v=«rabbi-abahu» ∧ personal))

theorem criterion (d p : Nat) (x : Prop) :
    test «rabbi-yochanan-b-napacha» d p x ∧ ¬test «rabbi-abahu» d p x ↔ p<d ∧ ¬x := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-abahu»] at * <;> grind

theorem boundary (d p k : Nat) (x : Prop) (_h : test «rabbi-abahu» d p x) :
    ¬test «rabbi-yochanan-b-napacha» d (p+k) x ↔ d-p≤k := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-abahu»] at * <;> grind

end Talmud.PersonalDesignation
