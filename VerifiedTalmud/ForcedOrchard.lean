import VerifiedTalmud.Catalog

namespace Talmud.ForcedOrchard
open Catalog

/- SOURCE: Bava Batra 40b:2–3.
MODELING: The orchard illustrates Rava’s exception for coercion. Model the threat as requiring both completed possession time and the ability to suppress the mortgage document. -/

def forcedOrchard (p : Person) (years : Nat) (suppress : Prop) (threat : Prop) := p=rava ∧ (3≤years ∧ suppress ∧ threat)

theorem criterion (years : Nat) (suppress : Prop) (threat : Prop) : ¬forcedOrchard rava years suppress threat ∧ forcedOrchard rava (years+1) suppress threat ↔ years=2 ∧ suppress ∧ threat := by
  unfold forcedOrchard at *
  grind

theorem consequence (years : Nat) (suppress : Prop) (threat : Prop) (h : 3≤years ∧ threat) : ¬forcedOrchard rava years suppress threat ↔ ¬suppress := by
  unfold forcedOrchard at *
  grind

end Talmud.ForcedOrchard
