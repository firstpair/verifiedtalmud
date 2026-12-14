import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 99b:16. Rav and Rabbi Yohanan offer different criteria in the alternative transmission.
MODEL: For a single disparagement track whether the target is a scholar and whether a scholar is present as witness to disparagement of a colleague.
-/
namespace Talmud.ScholarWitnessDisparagement
open Catalog

def test (v : Person) (t p : Prop) := (v=«rav» ∧ t) ∨ (v=«rabbi-yochanan-b-napacha» ∧ p)

theorem criterion (t p : Prop) :
    test «rav» t p ∧ ¬test «rabbi-yochanan-b-napacha» t p ↔ t ∧ ¬p := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (t p : Prop) :
    (test «rav» t p ↔ test «rabbi-yochanan-b-napacha» t p) ↔ (t ↔ p) := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.ScholarWitnessDisparagement
