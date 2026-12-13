import VerifiedTalmud.Catalog

namespace Talmud.LearningAndAmen
open Catalog

/- SOURCE: Berakhot 53b:30.
MODELING: Distinguish Rav's general exception for learners from the qualification concerning the actual concluding reading. Model pupil occasions as practice or actual reading. -/

def basic (p : Person) (pupil : Prop) := p=rav ∧ ¬pupil

def qualified (pupil : Prop) (actual : Prop) := ¬pupil ∨ actual

def occasions (pupil : Prop) (practice : Prop) (actual : Prop) := pupil → ¬(practice ↔ actual)

theorem exceptionToException (pupil : Prop) (practice : Prop) (actual : Prop) : occasions pupil practice actual → (qualified pupil actual ∧ ¬basic rav pupil ↔ pupil ∧ ¬practice) := by
  unfold basic qualified occasions at *
  grind

theorem commonRefusal (pupil : Prop) (practice : Prop) (actual : Prop) : occasions pupil practice actual → (¬qualified pupil actual ∧ ¬basic rav pupil ↔ pupil ∧ practice) := by
  unfold basic qualified occasions at *
  grind

end Talmud.LearningAndAmen
