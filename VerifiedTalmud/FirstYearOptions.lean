import VerifiedTalmud.Catalog

namespace Talmud.FirstYearOptions
open Catalog

/- SOURCE: Bekhorot 21a:2–4.
MODELING: Encode only the disjunction of the explanations offered for Simeon’s first-year report. Earlier conception means rejecting Zeiri’s restriction. These are textual possibilities, not biological claims. -/

def explain (p : Person) (zeiri partialMonth partialDay : Prop) :=
 p=«shimon-bar-yochai» ∧ (¬zeiri ∨ (zeiri ∧ partialMonth) ∨ (zeiri ∧ ¬partialMonth ∧ partialDay))

theorem third (z m d : Prop) (h : z) (k : ¬m) : explain «shimon-bar-yochai» z m d ↔ d := by
  unfold explain at *
  grind

theorem underdetermined (d : Prop) : explain «shimon-bar-yochai» True True d ∧ explain «shimon-bar-yochai» False True d := by
  unfold explain at *
  grind

end Talmud.FirstYearOptions
