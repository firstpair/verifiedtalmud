import VerifiedTalmud.Catalog

namespace Talmud.CellarRowsAndUse
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 1:1:1.
MODELING: Model the two rows identified by the House of Hillel by outer and upper status, limited to cellars where leaven is introduced. -/

def eligible (leaven : Prop) (outer : Prop) (upper : Prop) := leaven ∧ outer ∧ upper

def misreading (outer : Prop) (upper : Prop) := outer ∧ upper

theorem siteQualification (leaven : Prop) (outer : Prop) (upper : Prop) : misreading outer upper ∧ ¬eligible leaven outer upper ↔ outer ∧ upper ∧ ¬leaven := by
  unfold eligible misreading at *
  grind

theorem changingCellars (leaven : Prop) (outer : Prop) (upper : Prop) : ¬(eligible leaven outer upper ↔ eligible (¬leaven) outer upper) ↔ outer ∧ upper := by
  unfold eligible at *
  grind

end Talmud.CellarRowsAndUse
