import VerifiedTalmud.Catalog

namespace Talmud.TeachingHandles
open Catalog

/- SOURCE: Eruvin 21b:22–23.
MODELING: Rava supplies two pedagogical details. Compare the basket analogy about Solomon using an explicit bridge that the two together provide access. -/

def method (p : Person) (marks : Prop) (analogy : Prop) := p=rava ∧ marks ∧ analogy

def handles (p : Person) (marks : Prop) (analogy : Prop) (accessible : Prop) := p=«king-solomon» ∧ (marks ∧ analogy → accessible)

theorem jointRequirement (marks : Prop) (analogy : Prop) (accessible : Prop) : handles «king-solomon» marks analogy accessible → ¬accessible → ¬method rava marks analogy ∧ (¬marks ∨ ¬analogy) := by
  unfold method handles at *
  grind

theorem limitOfTheBridge  : handles «king-solomon» False True True ∧ handles «king-solomon» True False True ∧ ¬method rava False True := by
  unfold method handles at *
  grind

end Talmud.TeachingHandles
