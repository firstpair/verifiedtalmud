import VerifiedTalmud.Catalog

namespace Talmud.StudyHours
open Catalog

/- SOURCE: Shabbat 116b:3–5.
MODELING: Compare the reformulated location and time tests for ordinary reading of Writings on Sabbath. Keep Ashi’s alternative preservation of the first report distinct. -/

def readable (p : Person) atHall (studyTime : Prop) :=
 (p=rav ∧ (¬atHall)) ∨ (p=«shmuel-(amora)» ∧ (¬studyTime))

theorem contrast atHall (studyTime : Prop) : readable rav atHall studyTime ∧ ¬readable «shmuel-(amora)» atHall studyTime ↔ ¬atHall ∧ studyTime := by
  have ne : rav ≠ «shmuel-(amora)» := by decide
  unfold readable; grind

theorem intersection atHall (studyTime : Prop) : readable «shmuel-(amora)» atHall studyTime ∧ ¬readable rav atHall studyTime ↔ atHall ∧ ¬studyTime := by
  have ne : rav ≠ «shmuel-(amora)» := by decide
  unfold readable; grind

end Talmud.StudyHours
