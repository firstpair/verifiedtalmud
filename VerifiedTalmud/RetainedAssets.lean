import VerifiedTalmud.Catalog

namespace Talmud.RetainedAssets
open Catalog

/- SOURCE: Arakhin 28a:2.
MODELING: Isolate Eliezer’s partial dedication condition within one property class. Count whole positive gifts and retained units. -/

def qualifies (p : Person) (total : Nat) (dedicated : Nat) (retained : Nat) := p=Person.eliezer ∧ total=dedicated+retained ∧ 0<dedicated ∧ 0<retained

theorem minimumHolding (total : Nat) (dedicated : Nat) (retained : Nat) : qualifies Person.eliezer total dedicated retained → 2≤total := by
  unfold qualifies at *
  grind

theorem finalPermissibleUnit (total : Nat) (dedicated : Nat) (retained : Nat) : qualifies Person.eliezer total dedicated retained → (¬qualifies Person.eliezer total (dedicated+1) (retained-1) ↔ retained=1) := by
  unfold qualifies at *
  grind

end Talmud.RetainedAssets
