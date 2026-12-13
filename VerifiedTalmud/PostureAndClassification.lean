import VerifiedTalmud.Catalog

namespace Talmud.PostureAndClassification
open Catalog

/- SOURCE: Niddah 14b:11–13.
MODELING: Separate Rabbi Meir's standing distinction from the follow-up dispute over the grade of the status. Definite status entails impurity, but not conversely. -/

def meir (p : Person) (standing : Prop) (impure : Prop) := p=«rabbi-meir» ∧ (impure ↔ standing)

def yose (p : Person) (impure : Prop) := p=«rabbi-yose-b-chalafta» ∧ ¬impure

def grade (impure : Prop) (definite : Prop) := definite → impure

theorem commonPosture (standing : Prop) (impure : Prop) : meir «rabbi-meir» standing impure ∧ yose «rabbi-yose-b-chalafta» impure ↔ ¬standing ∧ ¬impure := by
  unfold meir yose at *
  grind

theorem gradeUnresolved (standing : Prop) (impure : Prop) : meir «rabbi-meir» standing impure → ((grade impure True ∧ grade impure False) ↔ standing) := by
  unfold meir grade at *
  grind

end Talmud.PostureAndClassification
