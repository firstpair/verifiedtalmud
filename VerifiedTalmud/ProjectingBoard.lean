import VerifiedTalmud.Catalog

namespace Talmud.ProjectingBoard
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 11:5:6.
MODELING: For Abun’s arrangement take outside three as strictly beyond three and width below four, measured in common units. -/

def plan (p : Person) (width : Nat) (gap : Nat) := p=«rabbi-abun-jerusalem» ∧ width<4 ∧ gap>3

theorem availableWidening (width : Nat) (gap : Nat) (extension : Nat) : plan «rabbi-abun-jerusalem» width gap → (plan «rabbi-abun-jerusalem» (width+extension) gap ↔ extension<4-width) := by
  unfold plan at *
  grind

theorem minimumProjection (width : Nat) (gap : Nat) : ¬plan «rabbi-abun-jerusalem» width gap ∧ plan «rabbi-abun-jerusalem» width (gap+1) ↔ width<4 ∧ gap=3 := by
  unfold plan at *
  grind

end Talmud.ProjectingBoard
