import VerifiedTalmud.Catalog

namespace Talmud.GalileeNotice
open Catalog

/- SOURCE: Avodah Zarah 5b:6–7.
MODELING: Restrict the disclosure test to a prior relevant sale. Group the four common eves together and distinguish the additional regional case of Rabbi Yose HaGelili. No inference about other pre-festival intervals. -/

def baseNotice (otherEve : Prop) (relatedSale : Prop) := relatedSale ∧ otherEve

def regional (p : Person) (otherEve : Prop) (atonement : Prop) (galilee : Prop) (relatedSale : Prop) := p=«rabbi-yose-hagelili» ∧ relatedSale ∧ (otherEve ∨ (atonement ∧ galilee))

theorem scopeOfEnlargement (otherEve : Prop) (atonement : Prop) (galilee : Prop) (relatedSale : Prop) : (regional «rabbi-yose-hagelili» otherEve atonement galilee relatedSale ∧ ¬baseNotice otherEve relatedSale) ↔ relatedSale ∧ ¬otherEve ∧ atonement ∧ galilee := by
  unfold baseNotice regional at *
  grind

theorem geographicSensitivity (otherEve : Prop) (atonement : Prop) (relatedSale : Prop) : ¬(regional «rabbi-yose-hagelili» otherEve atonement True relatedSale ↔ regional «rabbi-yose-hagelili» otherEve atonement False relatedSale) ↔ relatedSale ∧ atonement ∧ ¬otherEve := by
  unfold regional at *
  grind

end Talmud.GalileeNotice
