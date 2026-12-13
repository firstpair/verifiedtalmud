import VerifiedTalmud.Catalog

namespace Talmud.ReportedTeacher
open Catalog

/- SOURCE: Bava Batra 116a:6–10.
MODELING: Flags mean the student interpretation rather than the son interpretation. Separate what Yohanan transmits from a view attributed personally on biographical grounds. -/

def pair (p : Person) (yStudent : Prop) (jStudent : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (yStudent ↔ ¬jStudent)

def revised (p : Person) (jStudent : Prop) := p=«rabbi-yehoshua-b-levi» ∧ jStudent

theorem reassignment (yStudent : Prop) (jStudent : Prop) : pair «rabbi-yochanan-b-napacha» yStudent jStudent → revised «rabbi-yehoshua-b-levi» jStudent → ¬yStudent := by
  unfold pair revised at *
  grind

theorem personalConflict (yStudent : Prop) (jStudent : Prop) (personalStudent : Prop) : pair «rabbi-yochanan-b-napacha» yStudent jStudent → revised «rabbi-yehoshua-b-levi» jStudent → personalStudent → ¬(personalStudent ↔ yStudent) := by
  unfold pair revised at *
  grind

end Talmud.ReportedTeacher
