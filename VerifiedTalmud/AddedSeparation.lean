import VerifiedTalmud.Catalog

namespace Talmud.AddedSeparation
open Catalog

/- SOURCE: Berakhot 29a:15–17.
MODELING: The objection borrows Akiva’s independent blessing. Count retained blessings plus one distinct addition under the fixed-count reply. No attribution of an abridged rite to Akiva. -/

def inserted (p : Person) (kept : Nat) (total : Nat) := p=Person.akiva ∧ total=kept+1

theorem replacementNeeded (base : Nat) (kept : Nat) : inserted Person.akiva kept base → kept<base ∧ base-kept=1 := by
  unfold inserted at *
  grind

theorem twoFormats (base : Nat) (total : Nat) : inserted Person.akiva base total → (base=7 ∨ base=18) → (total=8 ∨ total=19) ∧ total≠base := by
  unfold inserted at *
  grind

end Talmud.AddedSeparation
