import VerifiedTalmud.Catalog

namespace Talmud.RainThanksgivingWording
open Catalog

/- SOURCE: Taanit 6b:16–17.
MODELING: Test the objection to Johanan's conclusion by contrasting an abundant majority with an exhaustive reading. Use positive discrete counts only as a semantic model. Rava's divine title supplies no numeric bound. -/

def majority (p : Person) (thanks : Nat) (allThanks : Nat) := p=«rabbi-yochanan-b-napacha» ∧ thanks≤allThanks ∧ allThanks<2*thanks

def complete (thanks : Nat) (allThanks : Nat) := thanks=allThanks

theorem smallestDistinction (thanks : Nat) (allThanks : Nat) : majority «rabbi-yochanan-b-napacha» thanks allThanks → ¬complete thanks allThanks → 3≤allThanks := by
  unfold majority complete at *
  grind

theorem oneOmitted (thanks : Nat) (allThanks : Nat) : thanks+1=allThanks → (majority «rabbi-yochanan-b-napacha» thanks allThanks ↔ 2<allThanks) := by
  unfold majority at *
  grind

end Talmud.RainThanksgivingWording
