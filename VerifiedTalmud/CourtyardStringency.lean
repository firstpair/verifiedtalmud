import VerifiedTalmud.Catalog

namespace Talmud.CourtyardStringency
open Catalog

/- SOURCE: Niddah 47b:7–8.
MODELING: Apply Rabbi's reported stringency convention to Yehuda's two nested courtyards conditionally on this being the subject of the question. Leave the alternative test variable. -/

def yehuda (p : Person) (inner : Prop) := p=«rabbi-yehudah-b-ilai» ∧ inner

def combined (p : Person) (inner : Prop) (otherRequires : Prop) := p=rabi ∧ (inner ∨ otherRequires)

theorem outerOnly (inner : Prop) (otherRequires : Prop) : combined rabi inner otherRequires ∧ ¬yehuda «rabbi-yehudah-b-ilai» inner ↔ ¬inner ∧ otherRequires := by
  unfold yehuda combined at *
  grind

theorem whereInformationMatters (inner : Prop) : (combined rabi inner True ↔ combined rabi inner False) ↔ yehuda «rabbi-yehudah-b-ilai» inner := by
  unfold yehuda combined at *
  grind

end Talmud.CourtyardStringency
