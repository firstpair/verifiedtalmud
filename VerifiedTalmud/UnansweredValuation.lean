import VerifiedTalmud.Catalog

namespace Talmud.UnansweredValuation
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 1:1:11–12.
MODELING: Use affirmative propositions for appraisal. In the text as printed the report in Samuel's name excludes the borrower too. Rav Yehuda's next question names three categories but the answer leaves the extorter unaddressed. Do not identify the disputed Abba. -/

def report (p : Person) (thief : Prop) (robber : Prop) (borrower : Prop) := p=«shmuel-(amora)» ∧ ¬thief ∧ ¬robber ∧ ¬borrower

def reply (thief : Prop) (robber : Prop) := ¬thief ∧ ¬robber

def fullDenial (thief : Prop) (robber : Prop) (extorter : Prop) := ¬thief ∧ ¬robber ∧ ¬extorter

theorem questionUnansweredInPart (thief : Prop) (robber : Prop) (borrower : Prop) (extorter : Prop) : report «shmuel-(amora)» thief robber borrower → reply thief robber ∧ (fullDenial thief robber extorter ↔ ¬extorter) := by
  unfold report reply fullDenial at *
  grind

theorem reverseComparison (thief : Prop) (robber : Prop) (borrower : Prop) (extorter : Prop) : fullDenial thief robber extorter → (report «shmuel-(amora)» thief robber borrower ↔ ¬borrower) := by
  unfold report fullDenial at *
  grind

end Talmud.UnansweredValuation
