import VerifiedTalmud.Catalog

namespace Talmud.PalaceFood
open Catalog

/- SOURCE: Megillah 13a:16–17.
MODELING: Two reported foods for Esther. Distinguish accounts of a single mutually exclusive serving from possible inclusion in a broader menu. -/

def first (p : Person) (pork : Prop) := p=«shmuel-(amora)» ∧ pork

def second (p : Person) (vegetables : Prop) := p=«rabbi-yochanan-b-napacha» ∧ vegetables

theorem incompatibilityPremise (vegetables : Prop) (pork : Prop) : first «shmuel-(amora)» pork → (¬(pork ∧ vegetables) ↔ ¬second «rabbi-yochanan-b-napacha» vegetables) := by
  unfold first second at *
  grind

theorem alternativeScope  : first «shmuel-(amora)» True ∧ second «rabbi-yochanan-b-napacha» True := by
  unfold first second at *
  grind

end Talmud.PalaceFood
