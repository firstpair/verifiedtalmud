import VerifiedTalmud.Catalog

namespace Talmud.ReasonAndHolding
open Catalog

/- SOURCE: Ketubot 84a:2–3.
MODELING: Test the proposed reconstruction, not the final law. The principle concerns stipulations contrary to Torah and the result concerns succession. -/

def reconstruction (p : Person) (voidRav : Prop) (inheritRav : Prop) := p=rav ∧ voidRav ∧ ¬inheritRav

def precedent (p : Person) (voidNasi : Prop) (inheritNasi : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ voidNasi ∧ inheritNasi

def quoted (voidRav : Prop) (voidNasi : Prop) (inheritRav : Prop) (inheritNasi : Prop) := (inheritRav ↔ inheritNasi) ∧ ¬(voidRav ↔ voidNasi)

theorem reversal (voidRav : Prop) (voidNasi : Prop) (inheritRav : Prop) (inheritNasi : Prop) : reconstruction rav voidRav inheritRav → precedent «rabban-shimon-b-gamliel-(ii)» voidNasi inheritNasi → (voidRav ↔ voidNasi) ∧ ¬(inheritRav ↔ inheritNasi) := by
  unfold reconstruction precedent at *
  grind

theorem necessaryRevision (voidRav : Prop) (voidNasi : Prop) (inheritRav : Prop) (inheritNasi : Prop) : precedent «rabban-shimon-b-gamliel-(ii)» voidNasi inheritNasi → quoted voidRav voidNasi inheritRav inheritNasi → inheritRav ∧ ¬voidRav := by
  unfold precedent quoted at *
  grind

end Talmud.ReasonAndHolding
