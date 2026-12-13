import VerifiedTalmud.Catalog

namespace Talmud.ReversionClause
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 9:1:11.
MODELING: Read Jeremiah in the original, where the English instead names Zeira. Compare his proposed general return with the reply excepting biblical inheritance even when the Jubilee operates. Hold the no-Jubilee half fixed. -/

def proposal (p : Person) (jubilee : Prop) (returns : Prop) := p=«rabbi-yirmeyah» ∧ (returns ↔ jubilee)

def exception (jubilee : Prop) (biblical : Prop) (returns : Prop) := returns ↔ jubilee ∧ ¬biblical

theorem discriminatingCase (jubilee : Prop) (biblical : Prop) (returns : Prop) : ¬(proposal «rabbi-yirmeyah» jubilee returns ↔ exception jubilee biblical returns) ↔ jubilee ∧ biblical := by
  unfold proposal exception at *
  grind

theorem whatAReturnProves (jubilee : Prop) (biblical : Prop) (returns : Prop) : returns → proposal «rabbi-yirmeyah» jubilee returns ∨ exception jubilee biblical returns → jubilee ∧ (exception jubilee biblical returns ↔ ¬biblical) := by
  unfold proposal exception at *
  grind

end Talmud.ReversionClause
