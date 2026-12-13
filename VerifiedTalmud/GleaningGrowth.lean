import VerifiedTalmud.Catalog
/-! 7:7:1. The order of dedication and recognition of the small clusters. Growth costs are distinguished from entitlement. -/
namespace Talmud.GleaningGrowth
open Catalog

abbrev claim (recognized dedicated : Nat) := recognized < dedicated
def owes (t : Option Person) (r d cost : Nat) :=
  if t = some «rabbi-yose-b-chalafta» ∧ claim r d then cost else 0

theorem positive (r d c : Nat) : owes (some «rabbi-yose-b-chalafta») r d c > owes none r d c ↔ r < d ∧ c > 0 := by
  simp [owes,claim]
  split <;> omega

theorem laterDedication (r d e c : Nat) (h : d ≤ e) :
    owes (some «rabbi-yose-b-chalafta») r d c ≤ owes (some «rabbi-yose-b-chalafta») r e c := by
  simp [owes,claim]
  split <;> split <;> omega

end Talmud.GleaningGrowth
