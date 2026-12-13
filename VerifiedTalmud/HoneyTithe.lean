import VerifiedTalmud.Catalog

namespace Talmud.HoneyTithe
open Catalog

/- SOURCE: Jerusalem Talmud Bikkurim 1:3:4.
MODELING: Compare the two candidates in Tanhuma’s argument by their tithe status, assuming the cited list contains only liable items. -/

def readings (dates : Prop) (literal : Prop) (tithe : Prop) := (dates ∨ literal) ∧ (dates → tithe) ∧ (literal → ¬tithe)

theorem resolution (dates : Prop) (literal : Prop) (tithe : Prop) : readings dates literal tithe → tithe → dates ∧ ¬literal := by
  unfold readings at *
  grind

theorem forceOfPremise (dates : Prop) (literal : Prop) (tithe : Prop) : ¬tithe → (readings dates literal tithe ↔ literal ∧ ¬dates) := by
  unfold readings at *
  grind

end Talmud.HoneyTithe
