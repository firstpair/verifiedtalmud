import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 2:1:14. Two readings of the plural describe patience toward both classes and at both stages of collection.
MODEL: Use four cells for righteous and wicked before and during collection. A class or stage is covered when it has at least one witness. Compare these minimal readings without attributing a denial of any cell.
-/
namespace Talmud.TwoFormsOfPatience
open Catalog

def test (v : Person) (a b c d : Prop) := v=«rabbi-shmuel-b-nahmani» ∧ (a ∨ b) ∧ (c ∨ d) ∨ v=«rabbi-yochanan-b-napacha» ∧ (a ∨ c) ∧ (b ∨ d)

theorem criterion (a b c d : Prop) :
    test «rabbi-shmuel-b-nahmani» a b c d ∧ ¬test «rabbi-yochanan-b-napacha» a b c d ↔ a ∧ c ∧ ¬b ∧ ¬d ∨ b ∧ d ∧ ¬a ∧ ¬c := by
  simp [test,«rabbi-shmuel-b-nahmani»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (a b c d : Prop) :
    test «rabbi-shmuel-b-nahmani» a b c d ∧ test «rabbi-yochanan-b-napacha» a b c d ↔ a ∧ d ∨ b ∧ c := by
  simp [test,«rabbi-shmuel-b-nahmani»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.TwoFormsOfPatience
