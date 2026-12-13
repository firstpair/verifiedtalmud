import VerifiedTalmud.Catalog

namespace Talmud.BarrierVessels
open Catalog

/- SOURCE: Shabbat 120a:9.
MODELING: Compare the two positions on vessels as a barrier. Water marks the proposed contents if filled. Consider only the full and empty cases. -/

def ordinary (p : Person) (filled : Prop) (empty : Prop) := p=«rabbi-shimon-b-nannas» ∧ (filled ∨ empty)

def restriction (p : Person) (newWare : Prop) (water : Prop) (filled : Prop) (empty : Prop) := p=«rabbi-yose-b-chalafta» ∧ (empty ∨ (filled ∧ ¬(newWare ∧ water)))

theorem scopeOfException (newWare : Prop) (water : Prop) (filled : Prop) (empty : Prop) : ¬(filled ∧ empty) → (ordinary «rabbi-shimon-b-nannas» filled empty ∧ ¬restriction «rabbi-yose-b-chalafta» newWare water filled empty ↔ newWare ∧ water ∧ filled) := by
  unfold ordinary restriction at *
  grind

theorem roleOfFilling (newWare : Prop) : (restriction «rabbi-yose-b-chalafta» newWare True False True ∧ ¬restriction «rabbi-yose-b-chalafta» newWare True True False) ↔ newWare := by
  unfold restriction at *
  grind

end Talmud.BarrierVessels
