import VerifiedTalmud.Catalog

namespace Talmud.SingleSeal
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:3:18.
MODELING: Use Yudan’s explanation of Rav and contrast the wine exception reported in Yohanan’s name. A wine case is in the intrinsic group. -/

def ravAllows (p : Person) (intrinsic : Prop) := p=rav ∧ ¬intrinsic

def otherAllows (p : Person) (wine : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬wine

theorem additionalCases (intrinsic : Prop) (wine : Prop) : otherAllows «rabbi-yochanan-b-napacha» wine ∧ ¬ravAllows rav intrinsic ↔ intrinsic ∧ ¬wine := by
  unfold ravAllows otherAllows at *
  grind

theorem noReverse (intrinsic : Prop) (wine : Prop) : (wine → intrinsic) → ravAllows rav intrinsic → otherAllows «rabbi-yochanan-b-napacha» wine := by
  unfold ravAllows otherAllows at *
  grind

end Talmud.SingleSeal
