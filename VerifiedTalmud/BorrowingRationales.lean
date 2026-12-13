import VerifiedTalmud.Catalog

namespace Talmud.BorrowingRationales
open Catalog

/- SOURCE: Avodah Zarah 6b:8.
MODELING: Abaye’s precaution and Rava’s common rationale. Compare explanatory coverage under hypothetical presence or absence of the concerns. -/

def first (p : Person) (lends : Prop) (borrows : Prop) (guard : Prop) := p=abaye ∧ (lends ∨ borrows ∧ guard)

def second (p : Person) (lends : Prop) (borrows : Prop) (thanks : Prop) := p=rava ∧ ((lends ∨ borrows) ∧ thanks)

theorem borrowingDivergence (lends : Prop) (borrows : Prop) (guard : Prop) (thanks : Prop) : borrows → ¬lends → ((first abaye lends borrows guard ↔ second rava lends borrows thanks) ↔ (guard ↔ thanks)) := by
  unfold first second at *
  grind

theorem loanContrast (lends : Prop) (borrows : Prop) (guard : Prop) (thanks : Prop) : lends → first abaye lends borrows guard ∧ (second rava lends borrows thanks ↔ thanks) := by
  unfold first second at *
  grind

end Talmud.BorrowingRationales
