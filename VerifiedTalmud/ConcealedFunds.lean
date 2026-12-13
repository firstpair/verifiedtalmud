import VerifiedTalmud.Catalog

namespace Talmud.ConcealedFunds
open Catalog

/- SOURCE: Bava Batra 51b:6–7.
MODELING: Rava’s sale and gift cases as reconciled with Judah’s hidden-money distinction. Test acquisition by the wife, independently of produce rights. -/

def concealedFunds (p : Person) (gift : Prop) (hidden : Prop) := p=rava ∧ (gift ∨ ¬hidden)

theorem criterion (hidden : Prop) : concealedFunds rava True hidden ∧ ¬concealedFunds rava False hidden ↔ hidden := by
  unfold concealedFunds at *
  grind

theorem consequence (gift : Prop) (hidden : Prop) : ¬concealedFunds rava gift hidden ↔ ¬gift ∧ hidden := by
  unfold concealedFunds at *
  grind

end Talmud.ConcealedFunds
