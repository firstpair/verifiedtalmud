import VerifiedTalmud.Catalog

namespace Talmud.FineSymmetry
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 3:3:2.
MODELING: Track the recipient of an otherwise payable fine in Akiva’s response only. Assume the entire balance goes to the recipient, with no deductions. Do not infer liability from this allocation. -/

def allocation (p : Person) (fine daughter estate : Nat) := p=Person.akiva ∧ daughter=fine ∧ daughter+estate=fine

theorem remainder (f d e : Nat) (h : allocation Person.akiva f d e) : e=0 := by
  unfold allocation at *
  grind

theorem equal (f : Nat) : (∃ d, allocation Person.akiva f d d) ↔ f=0 := by
  constructor
  · unfold allocation; grind
  · intro h; exact ⟨0,by unfold allocation; grind⟩

end Talmud.FineSymmetry
