import VerifiedTalmud.Catalog

namespace Talmud.MovingAndEating
open Catalog

/- SOURCE: Shabbat 128a:17–18.
MODELING: Interpret Rav's split alignment in this set-aside case. Test the proposed uniform restrictive inference from his school. -/

def splitView (p : Person) (eat : Prop) (move : Prop) := p=rav ∧ ¬eat ∧ move

def uniform (eat : Prop) (move : Prop) (restrictBoth : Prop) := restrictBoth → ¬eat ∧ ¬move

theorem movementObjection (eat : Prop) (move : Prop) (restrictBoth : Prop) : splitView rav eat move → (uniform eat move restrictBoth ↔ ¬restrictBoth) := by
  unfold splitView uniform at *
  grind

theorem whatTheStudentShows (eat : Prop) (move : Prop) : move → (splitView rav eat move ↔ ¬eat) := by
  unfold splitView at *
  grind

end Talmud.MovingAndEating
