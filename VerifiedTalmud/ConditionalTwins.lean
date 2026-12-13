import VerifiedTalmud.Catalog

namespace Talmud.ConditionalTwins
open Catalog

/- SOURCE: Temurah 24b:1–3.
MODELING: Simeon ben Gamliel excludes the indeterminate categories from conditional designation. Count the classified members of a twin pair under that exclusion. Selling one still counts it as designated. -/

def conditionalTwins (p : Person) (male : Nat) (female : Nat) (excluded : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (male+female+excluded=2)

theorem criterion (male : Nat) (female : Nat) (excluded : Nat) (h : conditionalTwins «rabban-shimon-b-gamliel-(ii)» male female excluded) : excluded=1 ↔ male+female=1 := by
  unfold conditionalTwins at *
  grind

theorem consequence (male : Nat) (female : Nat) (excluded : Nat) (h : conditionalTwins «rabban-shimon-b-gamliel-(ii)» male female excluded) : 0<male ∧ 0<female ↔ male=1 ∧ female=1 ∧ excluded=0 := by
  unfold conditionalTwins at *
  grind

end Talmud.ConditionalTwins
