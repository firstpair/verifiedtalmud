import VerifiedTalmud.Catalog

namespace Talmud.CisternShadow
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 6:6:2.
MODELING: The Yonatan key records only the unqualified name in this passage. Compare Jonathan’s shadow condition read with a simple town exception and with Abin’s classification of cisterns alongside fields. -/

def townRule (p : Person) (field : Prop) (shadow : Prop) := p=«rabbi-yonatan» ∧ (¬field ∨ shadow)

def qualified (p : Person) (field : Prop) (cistern : Prop) (shadow : Prop) := p=«rabbi-yonatan» ∧ (¬(field ∨ cistern) ∨ shadow)

theorem townCistern (field : Prop) (cistern : Prop) (shadow : Prop) : townRule «rabbi-yonatan» field shadow ∧ ¬qualified «rabbi-yonatan» field cistern shadow ↔ ¬field ∧ cistern ∧ ¬shadow := by
  unfold townRule qualified at *
  grind

theorem residualLocation (field : Prop) (cistern : Prop) (shadow : Prop) : ¬shadow → (qualified «rabbi-yonatan» field cistern shadow ↔ ¬field ∧ ¬cistern) := by
  unfold qualified at *
  grind

end Talmud.CisternShadow
