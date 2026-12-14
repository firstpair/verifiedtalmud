import VerifiedTalmud.Catalog

namespace Talmud.CompetingAnalogies
open Catalog

/- SOURCE: Kiddushin 34b:7–8.
MODELING: Test the hypothetical default analogies if either exemption text is omitted, assuming each missing exemption would be replaced by the competing obligation. Agreed means both exemptions are secure. -/

def assembly (appearance : Prop) (agreed : Prop) := ¬appearance → ¬agreed

def doorpost (tefillin : Prop) (agreed : Prop) := ¬tefillin → ¬agreed

theorem jointNecessity (tefillin : Prop) (appearance : Prop) (agreed : Prop) : assembly appearance agreed → doorpost tefillin agreed → agreed → tefillin ∧ appearance := by
  unfold assembly doorpost at *
  grind

theorem independentObstacles  : assembly True True ∧ ¬doorpost False True ∧ doorpost True True ∧ ¬assembly False True := by
  unfold assembly doorpost at *
  grind

end Talmud.CompetingAnalogies
