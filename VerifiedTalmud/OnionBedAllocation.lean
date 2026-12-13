import VerifiedTalmud.Catalog

namespace Talmud.OnionBedAllocation
open Catalog

/- SOURCE: Chullin 137a:16.
MODELING: Count separate peah designations for a positive number of onion beds among vegetables. The sages' single designation covers them all. No amount of produce is specified. -/

def separate (p : Person) (beds : Nat) (designations : Nat) := p=«rabbi-yose-b-chalafta» ∧ beds>0 ∧ designations=beds

def joint (beds : Nat) (designations : Nat) := beds>0 ∧ designations=1

theorem whenCompatible (beds : Nat) (designations : Nat) : separate «rabbi-yose-b-chalafta» beds designations ∧ joint beds designations ↔ beds=1 ∧ designations=1 := by
  unfold separate joint at *
  grind

theorem additionalBeds (beds : Nat) (designations : Nat) (extra : Nat) : separate «rabbi-yose-b-chalafta» beds designations → separate «rabbi-yose-b-chalafta» (beds+extra) (designations+extra) ∧ joint (beds+extra) 1 := by
  unfold separate joint at *
  grind

end Talmud.OnionBedAllocation
