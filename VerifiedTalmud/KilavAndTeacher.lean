import VerifiedTalmud.Catalog

namespace Talmud.KilavAndTeacher
open Catalog

/- SOURCE: Berakhot 4a:11–12.
MODELING: Model the two reported corrections, the first directed toward David and the second toward his teacher by Kilav. Kin learns denotes the presence of a correction received by this teacher from a member of David's family. No identification with the prophet Daniel is assumed. -/

def father (p : Person) (teacherCorrects : Prop) := p=«king-david» ∧ teacherCorrects

def son (p : Person) (sonCorrects : Prop) (teacherCorrected : Prop) (kinLearns : Prop) := p=«kilav» ∧ sonCorrects ∧ (sonCorrects → kinLearns) ∧ (kinLearns → teacherCorrected)

def oneWay (teacherCorrects : Prop) (teacherCorrected : Prop) := teacherCorrects → ¬teacherCorrected

theorem againstFixedRoles (teacherCorrects : Prop) (sonCorrects : Prop) (teacherCorrected : Prop) (kinLearns : Prop) : father «king-david» teacherCorrects → son «kilav» sonCorrects teacherCorrected kinLearns → ¬oneWay teacherCorrects teacherCorrected := by
  unfold father son oneWay at *
  grind

theorem limitOfTheFirstStory (teacherCorrects : Prop) : father «king-david» teacherCorrects → oneWay teacherCorrects False ∧ ¬oneWay teacherCorrects True := by
  unfold father oneWay at *
  grind

end Talmud.KilavAndTeacher
