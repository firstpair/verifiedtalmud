import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 5:1:7. Rabbi Yohanan contrasts saying offering instead of profane with the reverse error.
MODEL: Model only slips where intention and utterance differ, taking the operative sacred word as decisive.
-/
namespace Talmud.ReversedDesignation
open Catalog

def test (v : Person) (i x : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (¬i ∧ x)

theorem criterion (i x : Prop) :
    (test «rabbi-yochanan-b-napacha» i x ∨ test «rabbi-yochanan-b-napacha» x i) ↔ (i ↔ ¬x) := by
  simp [test] at * <;> grind

theorem boundary (i x : Prop) (q : i ↔ ¬x) :
    test «rabbi-yochanan-b-napacha» i x ↔ ¬test «rabbi-yochanan-b-napacha» x i := by
  simp [test] at * <;> grind

end Talmud.ReversedDesignation
