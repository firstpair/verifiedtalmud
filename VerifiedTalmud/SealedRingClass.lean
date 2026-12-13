import VerifiedTalmud.Catalog

namespace Talmud.SealedRingClass
open Catalog

/- SOURCE: Shabbat 59b:16–18.
MODELING: Following Rabbi Zeira's separation into two authorities, contrast the signet distinction and the inclusive ornament list. Hold other ring features fixed. -/

def distinction (p : Person) (hasSeal : Prop) (ornament : Prop) := p=«rav-zera» ∧ (ornament ↔ ¬hasSeal)

def inclusive (ornament : Prop) := ornament

theorem disputedFeature (hasSeal : Prop) (ornament : Prop) : ¬(distinction «rav-zera» hasSeal ornament ↔ inclusive ornament) ↔ hasSeal := by
  unfold distinction inclusive at *
  grind

theorem agreementClass (hasSeal : Prop) (ornament : Prop) : distinction «rav-zera» hasSeal ornament ∧ inclusive ornament ↔ ¬hasSeal ∧ ornament := by
  unfold distinction inclusive at *
  grind

end Talmud.SealedRingClass
