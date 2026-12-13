import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 30b:7-8. Rav accepts Joshua ben Korḥa’s combination for both asset classes. Ulla limits it to land.
MODEL: Hold all other testimony conditions fixed and allow simultaneous observation on both views.
-/
namespace Talmud.WitnessPropertyClasses
open Catalog

def test (v : Person) (land together : Prop) := v=«rav» ∨ v=«ulla» ∧ (land ∨ together)

theorem criterion (l t : Prop) :
    test «rav» l t ∧ ¬test «ulla» l t ↔ ¬l ∧ ¬t := by
  simp [test,«rav»,«ulla»] at * <;> grind

theorem boundary (l t : Prop) :
    test «ulla» l t ∧ ¬test «ulla» l False ↔ ¬l ∧ t := by
  simp [test,«rav»,«ulla»] at * <;> grind

end Talmud.WitnessPropertyClasses
