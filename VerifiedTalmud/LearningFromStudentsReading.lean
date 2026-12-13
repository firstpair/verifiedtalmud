import VerifiedTalmud.Catalog

namespace Talmud.LearningFromStudentsReading
open Catalog

/- SOURCE: Eruvin 53a:13–14.
MODELING: Compare explanations of Rabbi Yohanan's account. Count additional teachings from the teacher on this Mishnah, from the students, and from the teacher outside this Mishnah. Knowledge of character is excluded from the counts. The answers need not be exclusive. -/

def teacherOnly (p : Person) (teacherExtra : Nat) (outsideExtra : Nat) := p=«rabbi-yochanan-b-napacha» ∧ teacherExtra+outsideExtra=0

def mishnahOnly (p : Person) (teacherExtra : Nat) := p=«rabbi-yochanan-b-napacha» ∧ teacherExtra=0

def noMore (teacherExtra : Nat) (studentExtra : Nat) (outsideExtra : Nat) := teacherExtra+studentExtra+outsideExtra=0

theorem differentSources (teacherExtra : Nat) (studentExtra : Nat) (outsideExtra : Nat) : teacherOnly «rabbi-yochanan-b-napacha» teacherExtra outsideExtra → (¬noMore teacherExtra studentExtra outsideExtra ↔ 0<studentExtra) := by
  unfold teacherOnly noMore at *
  grind

theorem differentTexts (teacherExtra : Nat) (outsideExtra : Nat) : mishnahOnly «rabbi-yochanan-b-napacha» teacherExtra ∧ ¬teacherOnly «rabbi-yochanan-b-napacha» teacherExtra outsideExtra ↔ teacherExtra=0 ∧ 0<outsideExtra := by
  unfold teacherOnly mishnahOnly at *
  grind

end Talmud.LearningFromStudentsReading
