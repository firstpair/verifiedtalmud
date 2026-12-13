import VerifiedTalmud.Catalog

namespace Talmud.AppearancePrivacy
open Catalog

/- SOURCE: Shabbat 146b:14.
MODELING: In the drying example compare Rav’s extension into privacy and the alternative permitting the unobserved case. -/

def universal (p : Person) (prohibited : Prop) := p=rav ∧ prohibited

def distinction (privatePlace : Prop) (prohibited : Prop) := prohibited ↔ ¬privatePlace

theorem visibleCase (privatePlace : Prop) (prohibited : Prop) : universal rav prohibited ∧ distinction privatePlace prohibited ↔ prohibited ∧ ¬privatePlace := by
  unfold universal distinction at *
  grind

theorem discriminatingCase (privatePlace : Prop) (prohibited : Prop) : privatePlace → (universal rav prohibited ↔ ¬distinction privatePlace prohibited) := by
  unfold universal distinction at *
  grind

end Talmud.AppearancePrivacy
