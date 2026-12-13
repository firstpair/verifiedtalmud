import VerifiedTalmud.Catalog

namespace Talmud.SingleLiabilityPrinciple
open Catalog

/- SOURCE: Makkot 13b:9.
MODELING: Model Rabbi Akiva's single-liability reasoning for one adjudication by counts of two distinct heads. The bound is on the sum, without choosing the surviving head. -/

def capRule (p : Person) (first : Nat) (second : Nat) (total : Nat) := p=Person.akiva ∧ total=first+second ∧ total≤1

theorem noCumulation (first : Nat) (second : Nat) (total : Nat) : capRule Person.akiva first second total → 0<first → first=1 ∧ second=0 := by
  unfold capRule at *
  grind

theorem recoveringTheCount (first : Nat) (second : Nat) (total : Nat) : first≤1 → second≤1 → total=first+second → (capRule Person.akiva first second total ↔ first=0 ∨ second=0) := by
  unfold capRule at *
  grind

end Talmud.SingleLiabilityPrinciple
