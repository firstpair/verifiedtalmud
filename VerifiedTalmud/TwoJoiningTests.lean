import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 26b:4-5. Rabbi Yehoshua ben Korḥa allows successive observations. Rabbi Natan allows separate appearances in court.
MODEL: Relax one timing requirement at a time to show their independence. Do not infer either authority’s view on the other requirement.
-/
namespace Talmud.TwoJoiningTests
open Catalog

def test (v : Person) (seen heard : Prop) := (seen ∨ v=«rabbi-yehoshua-b-korha») ∧ (heard ∨ v=«rabbi-natan-habavli»)

theorem separate (s h : Prop) :
    test «rabbi-yehoshua-b-korha» s h ∧ ¬test «rabbi-natan-habavli» s h ↔ h ∧ ¬s := by
  simp [test,«rabbi-yehoshua-b-korha»,«rabbi-natan-habavli»] at * <;> grind

theorem neither (s h : Prop) :
    ¬test «rabbi-yehoshua-b-korha» s h ∧ ¬test «rabbi-natan-habavli» s h ↔ ¬s ∧ ¬h := by
  simp [test,«rabbi-yehoshua-b-korha»,«rabbi-natan-habavli»] at * <;> grind

end Talmud.TwoJoiningTests
