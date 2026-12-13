import VerifiedTalmud.Catalog

namespace Talmud.BorderTreePortions
open Catalog

/- SOURCE: Jerusalem Talmud Orlah 1:1:17.
MODELING: For one tree planted on both sides, compare Rabbi's whole-tree status with Rabban Shimon ben Gamliel's side-based assignment. Count produce in equal units before any later mixing. -/

def whole (p : Person) (inside : Nat) (outside : Nat) (liable : Nat) := p=rabi ∧ liable=inside+outside

def splitRule (p : Person) (inside : Nat) (liable : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ liable=inside

theorem observableDistinction (inside : Nat) (outside : Nat) (liable : Nat) : whole rabi inside outside liable ∨ splitRule «rabban-shimon-b-gamliel-(ii)» inside liable → (whole rabi inside outside liable ∧ splitRule «rabban-shimon-b-gamliel-(ii)» inside liable ↔ outside=0) := by
  unfold whole splitRule at *
  grind

theorem measureOfExtension (i : Nat) (o a b : Nat) : whole rabi i o a → splitRule «rabban-shimon-b-gamliel-(ii)» i b → b≤a ∧ a-b=o := by
  unfold whole splitRule at *
  grind

end Talmud.BorderTreePortions
