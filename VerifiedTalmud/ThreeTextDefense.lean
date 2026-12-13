import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 52b:9. Yoḥanan says the absence of the three verses would leave Israel unable to stand.
MODEL: Read this counterfactual as collective necessity only. Do not assume that losing one text is fatal.
-/
namespace Talmud.ThreeTextDefense
open Catalog

def test (v : Person) (stands first second third : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (¬first ∧ ¬second ∧ ¬third → ¬stands)

theorem criterion (a b c : Prop) :
    test «rabbi-yochanan-b-napacha» True a b c ↔ a ∨ b ∨ c := by
  simp [test] at * <;> grind

theorem boundary (s : Prop) :
    test «rabbi-yochanan-b-napacha» s False False True ∧ test «rabbi-yochanan-b-napacha» s False True False ∧ test «rabbi-yochanan-b-napacha» s True False False := by
  simp [test] at * <;> grind

end Talmud.ThreeTextDefense
