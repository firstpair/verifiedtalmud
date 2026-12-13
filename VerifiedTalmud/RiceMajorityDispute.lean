import VerifiedTalmud.Catalog

namespace Talmud.RiceMajorityDispute
open Catalog

/- SOURCE: Jerusalem Talmud Challah 3:5:2.
MODELING: Hold quantity and other requirements fixed. Compare Ila's majority with taste to Huna's reply for rice before the objections, not the resolution for other species. -/

def both (p : Person) (wheat : Nat) (rice : Nat) (taste : Prop) := p=«rabbi-ila-jerusalem» ∧ rice<wheat ∧ taste

def tasteTest (p : Person) (taste : Prop) := p=«rav-huna» ∧ taste

theorem balanceCase (wheat : Nat) (rice : Nat) (taste : Prop) : tasteTest «rav-huna» taste ∧ ¬both «rabbi-ila-jerusalem» wheat rice taste ↔ taste ∧ wheat≤rice := by
  unfold both tasteTest at *
  grind

theorem restoringMajority (wheat : Nat) (rice : Nat) (taste : Prop) : tasteTest «rav-huna» taste → ¬both «rabbi-ila-jerusalem» wheat rice taste → ∀ n, both «rabbi-ila-jerusalem» (wheat+n) rice taste ↔ rice-wheat+1≤n := by
  unfold both tasteTest at *
  grind

end Talmud.RiceMajorityDispute
