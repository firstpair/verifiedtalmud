import VerifiedTalmud.Catalog

namespace Talmud.ChangedDesignation
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 6:5:3.
MODELING: Use Eliezer’s proposed Reuben to Simeon counterexample and leave Joshua’s comparability challenge distinct. Compare a blanket inference with one limited to analogous cases. -/

def caseStudy (p : Person) (proper : Prop) (liable : Prop) := p=Person.eliezer ∧ proper ∧ liable

def blanket (proper : Prop) (liable : Prop) := proper → ¬liable

def limited (proper : Prop) (liable : Prop) (comparable : Prop) := proper ∧ comparable → ¬liable

theorem refutation (proper : Prop) (liable : Prop) : caseStudy Person.eliezer proper liable → ¬blanket proper liable := by
  unfold caseStudy blanket at *
  grind

theorem limitOfChallenge (proper : Prop) (liable : Prop) (comparable : Prop) : caseStudy Person.eliezer proper liable → (limited proper liable comparable ↔ ¬comparable) := by
  unfold caseStudy limited at *
  grind

end Talmud.ChangedDesignation
