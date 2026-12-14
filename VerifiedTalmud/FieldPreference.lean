import VerifiedTalmud.Catalog

namespace Talmud.FieldPreference
open Catalog

/- SOURCE: Eruvin 17b:3.
MODELING: Represent the stated pairwise choices by strict preference ranks, smaller preferred. Deriving the unmentioned comparison assumes a transitive ranking. -/

def order (unworked : Nat) (plowed : Nat) (sown : Nat) := unworked<plowed ∧ plowed<sown

theorem transitivePreference (unworked : Nat) (plowed : Nat) (sown : Nat) : order unworked plowed sown → unworked+2≤sown := by
  unfold order at *
  grind

theorem middlePossibility (unworked : Nat) (sown : Nat) : (∃ m : Nat, order unworked m sown) ↔ unworked+2≤sown := by
  constructor
  · rintro ⟨m,h⟩; unfold order at h; omega
  · intro h; exact ⟨unworked+1,by unfold order; omega⟩

end Talmud.FieldPreference
