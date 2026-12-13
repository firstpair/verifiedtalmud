import VerifiedTalmud.Catalog

namespace Talmud.PairedMealReports
open Catalog

/- SOURCE: Berakhot 40a:4.
MODELING: Count paired occasions under Hiyya's two post-meal instructions, ignoring health claims. The two counts record fulfillment of each instruction. Assume every occasion satisfies at least one. -/

def coverage (p : Person) (occasions : Nat) (first : Nat) (second : Nat) (both : Nat) := p=«rabbi-chiyya» ∧ first≤occasions ∧ second≤occasions ∧ first+second=occasions+both

theorem completeCompliance (occasions : Nat) (first : Nat) (second : Nat) (both : Nat) : coverage «rabbi-chiyya» occasions first second both → (both=occasions ↔ first=occasions ∧ second=occasions) := by
  unfold coverage at *
  grind

theorem singleOmissions (occasions : Nat) (first : Nat) (second : Nat) (both : Nat) : coverage «rabbi-chiyya» occasions first second both → occasions-both=(occasions-first)+(occasions-second) ∧ both≤first ∧ both≤second := by
  unfold coverage at *
  grind

end Talmud.PairedMealReports
