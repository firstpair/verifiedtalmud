import VerifiedTalmud.Catalog

namespace Talmud.PresentWording
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 8:8:1.
MODELING: Compare Judah’s formula with Yose’s waiver of the additional present wording in the specified transfer, keeping the after-death provision. -/

def first (p : Person) (written : Prop) (today : Prop) (afterDeath : Prop) := p=«rabbi-yehudah-b-ilai» ∧ written ∧ today ∧ afterDeath

def second (p : Person) (written : Prop) (afterDeath : Prop) := p=«rabbi-yose-b-chalafta» ∧ written ∧ afterDeath

theorem omissionCase (written : Prop) (today : Prop) (afterDeath : Prop) : second «rabbi-yose-b-chalafta» written afterDeath ∧ ¬first «rabbi-yehudah-b-ilai» written today afterDeath ↔ written ∧ afterDeath ∧ ¬today := by
  unfold first second at *
  grind

theorem recovery (written : Prop) (afterDeath : Prop) : first «rabbi-yehudah-b-ilai» written True afterDeath ↔ second «rabbi-yose-b-chalafta» written afterDeath := by
  unfold first second at *
  grind

end Talmud.PresentWording
