import VerifiedTalmud.Catalog

namespace Talmud.SecondAcquisition
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 3:1:11.
MODELING: Use Zeira’s invocation of the no-return verse if the second acquisition was complete. Model the stated bar as incompatible with return, without a converse. -/

def claim (p : Person) (secondComplete : Prop) (barred : Prop) := p=«rav-zera» ∧ (secondComplete → barred)

def effect (barred : Prop) (returnPossible : Prop) := barred → ¬returnPossible

theorem evidenceAgainstCompletion (secondComplete : Prop) (barred : Prop) (returnPossible : Prop) : claim «rav-zera» secondComplete barred → effect barred returnPossible → returnPossible → ¬secondComplete := by
  unfold claim effect at *
  grind

theorem noAutomaticPermission (secondComplete : Prop) : ¬secondComplete → claim «rav-zera» secondComplete True ∧ effect True False ∧ claim «rav-zera» secondComplete False ∧ effect False True := by
  unfold claim effect at *
  grind

end Talmud.SecondAcquisition
