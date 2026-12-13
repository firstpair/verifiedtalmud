import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 13:1:1. Ḥanan requires an oath only at the end, Dosa follows the requirement at both stages.
MODEL: Evaluate satisfaction of minimum oath requirements in a completed case.
-/
namespace Talmud.OverseasSupportOaths
open Catalog

def test (v : Person) (initial finalOath : Prop) := finalOath ∧ (v=«chanan-ben-avshalom» ∨ v=«rabbi-dosa-b-harkinas» ∧ initial)

theorem criterion (i f : Prop) :
    test «chanan-ben-avshalom» i f ∧ ¬test «rabbi-dosa-b-harkinas» i f ↔ f ∧ ¬i := by
  simp [test,«chanan-ben-avshalom»,«rabbi-dosa-b-harkinas»] at * <;> grind

theorem boundary (f i : Prop) :
    test «rabbi-dosa-b-harkinas» i f ↔ test «chanan-ben-avshalom» i f ∧ test «chanan-ben-avshalom» f i := by
  simp [test,«chanan-ben-avshalom»,«rabbi-dosa-b-harkinas»] at * <;> grind

end Talmud.OverseasSupportOaths
